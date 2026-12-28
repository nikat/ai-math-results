// Reference accelerator for the stack extension. Reads raw input independently.
// g++ -O3 -std=c++17 -march=native sweep.cpp -o sweep
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using V=vector<uint8_t>;
using U=uint64_t;
template<class T> T get(ifstream& f){
    T t=0;
    for(unsigned i=0;i<sizeof(T);i++){int v=f.get();assert(v!=EOF);t|=T(v)<<(8*i);}
    return t;
}
void trans(V &a){
    int k=a.size();assert(k&&!(k&(k-1)));
    for(int b=1;b<k;b*=2)
        for(int j=0;j<k;j+=2*b)for(int i=j;i<j+b;i++)a[i]^=a[i+b];
}
void put(ofstream& f,int a,int b){ f.put(a);f.put(b); }
void unpack(const string &path){
    ifstream s(path+".seed",ios::binary);assert(s);
    int k=get<uint32_t>(s);
    array<int,11> d;array<V,11> words;
    for(int &a:d)a=get<uint32_t>(s);
    for(auto &a:words){a.resize(get<uint32_t>(s));s.read((char*)a.data(),a.size());}
    V y(k);s.read((char*)y.data(),k);assert(s&&s.peek()==EOF);
    trans(y);
    ofstream out(path+".bin",ios::binary);
    put(out,1,3);
    int i=0;
    for(int j=0;j<k;j++){
        put(out,y[j]?20:7,0);
        if(i<11&&d[i]==k-1-j){
            for(auto v:words[i])put(out,v?22:9,0);
            i++;
        }
    }
    assert(i==11&&out);
}
struct Pulse{ int t;unsigned mask;bool test; };
struct Block{
    U x=0,ones=0;
    int n=0;
    void set(int l){assert(0<l&&l<=64);n=l;ones=~U(0)>>(64-n);}
    int bit()const{return __builtin_parityll(x);}
    void act(int &p,int q){
        p^=1^q; // undo after using it as the XOR constant
        U a=x;
        a^=a<<1;a^=a<<2;a^=a<<4;a^=a<<8;a^=a<<16;a^=a<<32;
        x=(a^(p?ones:0))&ones;
        p=(x>>(n-1))^1^q;
    }
    void idle(int p,int q){
        if(!p){if(q)x^=ones;return;}
        if(!q){set(__builtin_popcountll(x));x=ones;return;}
        U z=0;assert(n<=32);
        for(int j=0;j<n;j++)if((x>>j)&1)z|=U(3)<<(2*j);
        set(2*n);x=z;
    }
    V word()const{V a(n);for(int i=0;i<n;i++)a[i]=(x>>i)&1;return a;}
};
void run(const string &path,bool verify){
    ifstream f(path+".bin",ios::binary);assert(f);
    assert(f.get()==1&&f.get()==3);
    V y;array<int,11> at;array<V,11> blocks;
    int m=0;
    for(;;){
        int a=f.get();if(a==EOF)break;
        assert(f.get()==0);
        if(a==7||a==20)y.push_back(a==20);
        else{
            assert(a==9||a==22);
            if(!m||at[m-1]!=int(y.size())){assert(m<11);at[m++]=y.size();}
            blocks[m-1].push_back(a==22);
        }
    }
    int k=y.size();
    assert(m==11);trans(y);
    vector<Pulse> program;
    ifstream check(path+".check",ios::binary);
    int ones=0;
    for(int t=0;t<k;t++)if(y[t]){
        ones++;
        unsigned mask=0;
        for(int i=0;i<m;i++){
            int d=k-at[i],z=0;
            for(int a=d;a;a=(a-1)&d)z^=y[(t-a)&(k-1)];
            mask|=z<<i;
        }
        if(!mask)continue; // q=0 and the identity on all blocks
        if(verify){assert(get<uint32_t>(check)==unsigned(t));assert(get<uint16_t>(check)==mask);}
        program.push_back({t,mask,!y[(t+1)&(k-1)]});
    }
    if(verify)assert(check.peek()==EOF);
    cout<<path<<" K="<<k<<" pulses="<<ones<<" nonempty="<<program.size()<<flush;
    // Physical words for all blocks except the fixed-length ring at address 6.
    // On this ring p=0 whenever passive, checked below. Use its logical bits.
    Block w[11];V c=blocks[6];trans(c);unsigned h=0,end=c.size()-1;
    for(int i=0;i<11;i++)if(i!=6){
        w[i].set(blocks[i].size());
        for(int j=0;j<w[i].n;j++)w[i].x|=U(blocks[i][j])<<j;
    }
    int grow=0,shrink=0;
    for(int rev=0;rev<2000;rev++){
        for(const auto &e:program){
            unsigned mask=e.mask;
            int q=0,p=0;
            for(unsigned z=mask;z;z&=z-1){
                int i=__builtin_ctz(z);
                q^=i==6?c[h]:w[i].bit();
            }
            if((mask&63)==0){
                if(q)for(int i=0;i<6;i++)w[i].x^=w[i].ones;
            }else for(int i=0;i<6;i++){
                if(mask>>i&1)w[i].act(p,q);
                else{
                    if(p&&(i==3||i==5)){if(q)grow++;else shrink++;}
                    w[i].idle(p,q);
                }
            }
            if(mask&64){
                p^=c[h];c[h]=1^p^q;h=(h+1)&end;
            }else{assert(!p); c[(h+end)&end]^=q;}
            for(int i=7;i<11;i++){
                if(mask>>i&1)w[i].act(p,q);
                else w[i].idle(p,q);
            }
            assert(p==q);
            if(q&&e.test){
                // At t+1 the next program bit is zero. The report is after its W pass.
                U ticks=U(rev)*k+e.t+2;
                rotate(y.begin(),y.begin()+ticks%k,y.end());trans(y);
                rotate(c.begin(),c.begin()+h,c.end());trans(c);
                for(int i=0;i<11;i++)blocks[i]=i==6?c:w[i].word();
                ofstream o(path+".frame",ios::binary);
                put(o,5,3);
                int i=0;
                for(int j=0;j<k;j++){
                    put(o,y[j]?19:6,y[j]?24:11);
                    if(i<11&&at[i]==j+1){
                        for(auto v:blocks[i])put(o,v?21:8,15+13*v+y[j]);
                        i++;
                    }
                }
                assert(i==11&&o);
                auto a=blocks[3],b=blocks[5];
                assert(!a.empty()&&blocks[4].size()==1);rotate(a.begin(),a.begin()+1,a.end());a.back()=blocks[4][0];trans(a);trans(b);assert(a.size()==b.size());
                cout<<" periods="<<rev+1<<" ticks="<<ticks<<" grow="<<grow<<" filter="<<shrink
                    <<" frame="<<o.tellp()<<" Z=";
                for(size_t j=0;j<a.size();j++)cout<<(a[j]^b[j]);
                for(int z:b)cout<<z;
                cout<<endl;
                return;
            }
        }
    }
    throw runtime_error("no report by test cap");
}
int main(int argc,char**argv){
    for(int i=1;i<argc;i++){
        string a=argv[i];
        if(a=="--raw"){assert(i+1<argc);run(argv[++i],false);}
        else{unpack(a);run(a,true);}
    }
}
