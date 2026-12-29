// Finite exclusion on the mixed critical matrices. Standard C++17.
#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using Perm = array<unsigned char,32>;
using Pair = array<Perm,2>;
static Perm T;
static Pair actions(const string& a,const string& b) {
    Pair h{};
    for (int n=2;n<=32;n*=2) {
        Pair g{};
        for(int j=0;j<2;++j) for(int i=0;i<n;i+=2){
            g[j][i]=2*h[j][i/2]+1;
            g[j][i+1]=i;
        }
        for(int j=0;j<2;++j) {
            const auto& w=j?b:a;
            for(int i=0;i<n;i++) {
                int x=i;
                for(char c:w) x=c=='C'?(x+n-1)%n:g[c-'A'][x];
                h[j][i]=x;
            }
        }
    }
    return h;
}
struct Element {
    Perm g;
    int cost;
};
static Element mul(const Element& f,const Element& g) {
    Element v;
    for(int i=0;i<32;++i)v.g[i]=g.g[f.g[i]];
    v.cost=f.cost^g.cost;
    return v;
}
int pivot(const Perm& g){
    for(int r=1;r<32;r*=2)
        for(int i=0;i<r;i++)
            if(g[i]&r)return r+i;
    return 0;
}
struct Basis {
    Element rows[32]{};
    bool used[32]{};
    bool even=true;
    int reduce(Element& v)const{
        int k;
        while((k=pivot(v.g)) && used[k])v=mul(v,rows[k]);
        return k;
    }
    void build(vector<Element> todo){
        for(size_t a=0;a<todo.size();a++){
            Element v=todo[a];
            int k=reduce(v);
            if(!k){if(v.cost){even=false;return;}continue;}
            rows[k]=v;used[k]=true;
            for(int j=1;j<32;j++)if(used[j])
                todo.push_back(k<=j?mul(v,rows[j]):mul(rows[j],v));
        }
    }
};
static map<Perm,Basis> cache;
bool excludes(const Pair& h){
    // A generator of odd root flip and T alone must generate the other
    // if an odd-length identity exists (maximal subgroup argument).
    for(int i=0;i<2;i++)if(h[i][0]&1){
        Perm g=h[i];
        int m=g[0];
        for(auto&x:g)x=(x+32-m)%32;
        auto it=cache.try_emplace(g);
        auto& b=it.first->second;
        if(it.second)b.build({{T,1},{g,0}});
        assert(b.even);
        Element v{h[1-i],1};
        return b.reduce(v)!=0 || v.cost==0;
    }
    Basis b;
    auto small=[](Perm g){for(int j=0;j<32;j++)g[j]=j/16*16+g[j%16]%16;return g;};
    b.build({{small(T),1},{small(h[0]),1},{small(h[1]),1}});
    return b.even;
}
string word(const string& shape,int gaps){
    string w(gaps%16,'C');
    for(char c:shape){gaps/=16;w+=c;w.append(gaps%16,'C');}
    return w;
}
int main(int argc,char** argv){
    for(int i=0;i<32;i++)T[i]=(i+31)%32;
    int limit=argc>1?stoi(argv[1]):4096;
    for(int family=0;family<3;family++){
        unsigned long long cnt=0,even=0;
        for(int x=0;x<limit;x++)for(int y=0;y<4096;y++){
            const int w=x*4096+y;
            auto a=word(family==0?"AB":family==1?"ABB":"BAB",w);
            auto b=word(family==0?"AA":"A",w>>(family?16:12));
            if(family==0){
                if(b.size()%2 || (b.find('A')^b.rfind('A'))%2)continue;
            }else{
                if((a.size()+b.size())%2==0 || (a.find('B')^a.rfind('B'))%2)continue;
            }
            if((a.size()|b.size())%2==0){
                if((w&0x888888)!=0)continue;
                even++;
            }
            auto h=actions(a,b);
            if(!excludes(h)){
                cout<<"Miss "<<a<<" "<<b<<" "<<x<<" "<<y<<endl;
                return 1;
            }
            cnt++;
        }
        cout<<family<<" checked "<<cnt<<" both_even "<<even<<" cached "<<cache.size()<<endl;
    }
}
