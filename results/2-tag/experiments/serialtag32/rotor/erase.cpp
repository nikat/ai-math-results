// Literal 2-tag erasure of the full output. Reads only the TSV and the frame.
#include <deque>
#include <sstream>
#include <fstream>
#include <vector>
#include <iostream>
#include <cassert>
using namespace std;
int main(int argc,char**argv){
    vector<vector<unsigned char>> rules;
    ifstream t("SerialTag32.tsv");string s;getline(t,s);
    while(getline(t,s)){
        istringstream row(s);
        string id,name,rhs;
        getline(row,id,'\t');getline(row,name,'\t');getline(row,rhs,'\t');
        assert(stoul(id)==rules.size());
        vector<unsigned char> a;int k;
        while(row>>k)a.push_back(k);
        rules.push_back(a);
    }
    assert(rules.size()==32);
    for(int j=1;j<argc;j++){
        ifstream f(argv[j],ios::binary);assert(f);
        deque<unsigned char> w((istreambuf_iterator<char>(f)),{});
        size_t start=w.size(),n=0;
        assert(w[0]==5&&w[1]==3);
        while(w.size()>1){
            unsigned a=w.front();w.pop_front();
            if(n>0)assert(a!=5||w.front()!=3);
            w.pop_front();
            for(auto b:rules.at(a))w.push_back(b);
            n++;assert(n<=start);
        }
        assert(n==start&&w.size()==1&&w.front()==0);
        cout<<argv[j]<<" literal steps="<<n<<" final=_"<<endl;
    }
}
