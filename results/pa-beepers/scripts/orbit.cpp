// Exhaustive one-pair contractions of Guard25, allowing earlier or later arrival.
// Check successive boundaries on the actual blank run, ignoring all signals.
// Each sample is normalized by translating its starting head position to 0.
// The first is blank boot. Every other sample starts at the preceding endpoint.
// The displacement is always -2 and the entire tape is tested at each boundary.
// Build with c++ -O3 -std=c++17 orbit.cpp -o orbit
// Run with ./orbit Guard25.tm or ./orbit Guard25.tm --exact
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

struct Arm { int write, direction, target; };
using Row = std::array<Arm,2>;
using Table = std::array<Row,25>;
using Tape = std::vector<unsigned char>;
struct Sample {
  std::vector<int> digits; // Empty = cold start
  int moves; // Baseline only
  std::vector<int> expected;
};

const std::vector<Sample> tests = {
  {{}, 12, {0}},
  {{0}, 54, {3}},
  {{3}, 96, {2,1}},
  {{2,1}, 140, {2,0,1}},
  {{2,0,1}, 42, {2,0,0,0,0}},
  {{2,0,0,0,0}, 128, {1,1,1,1}},
  {{1,1,1,1}, 292, {1,1,1,0,1}},
  {{1,1,1,0,1}, 42, {1,1,1,0,0,0,0}},
  {{1,1,1,0,0,0,0}, 298, {1,1,0,1,1,0,0}},
  {{1,1,0,1,1,0,0}, 144, {1,1,0,1,0,1,0,0}},
  {{1,1,0,1,0,1,0,0}, 62, {1,1,0,1,0,0,0,0,0,0}},
  {{1,1,0,1,0,0,0,0,0,0}, 102, {1,1,0,0,0,0,0,0,0,0,0,0}},
  {{1,1,0,0,0,0,0,0,0,0,0,0}, 294, {1,0,1,0,1,0,1,0,1,0}},
  {{1,0,1,0,1,0,1,0,1,0}, 52, {1,0,1,0,1,0,1,0,0,0,0,0}},
  {{1,0,1,0,1,0,1,0,0,0,0,0}, 92, {1,0,1,0,1,0,0,0,0,0,0,0,0,0}},
  {{1,0,1,0,1,0,0,0,0,0,0,0,0,0}, 132, {1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0}},
  {{1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0}, 172, {1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}},
  {{1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}, 212, {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}},
  {{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}, 282, {22}},
  {{22}, 1388, {21,1}},
  {{21,1}, 1508, {21,0,1}},
  {{21,0,1}, 42, {21,0,0,0,0}},
  {{21,0,0,0,0}, 1652, {20,5}},
  {{20,5}, 1976, {20,4,1}},
  {{20,4,1}, 2008, {20,4,0,1}},
  {{20,4,0,1}, 42, {20,4,0,0,0,0}},
  {{20,4,0,0,0,0}, 2246, {20,3,5}},
  {{20,3,5}, 230, {20,3,4,1}},
  {{20,3,4,1}, 2568, {20,3,4,0,1}},
  {{20,3,4,0,1}, 42, {20,3,4,0,0,0,0}},
  {{20,3,4,0,0,0,0}, 288, {20,3,3,3,1}},
};

Table read_table(const char *name) {
  std::ifstream f(name);
  Table t;
  std::string token;
  if (!(f>>token) || token!="entry=22") throw std::runtime_error("Invalid entry");
  for (int i=0;i<25;++i) {
    int row;
    if (!(f>>row) || row!=i) throw std::runtime_error("Invalid row");
    for (auto& a:t[i]) {
      if (!(f>>token) || token.size()<3 || (token[0]!='0' && token[0]!='1')
          || (token[1]!='L' && token[1]!='R')) throw std::runtime_error("Invalid arm");
      a={token[0]-'0',token[1]=='R'?1:-1,std::stoi(token.substr(2))};
      if (a.target<0 || a.target>=25) throw std::runtime_error("Invalid target");
    }
  }
  if (f>>token) throw std::runtime_error("Trailing tokens");
  return t;
}

Tape encode(const std::vector<int>& word,int h,int start) {
  Tape tape(2*start+1);
  if (word.empty()) return tape;
  tape[h+1]=1;
  int x=h+2;
  for (auto it=word.rbegin();it!=word.rend();++it) {
    for (int i=0;i<*it;++i) { tape[x]=1; x+=2; }
    tape[x]=tape[x+1]=1; x+=2;
  }
  tape[x]=tape[x+1]=1;
  return tape;
}

int limit(const Sample& test) {
  int s=0;
  for (auto d:test.digits) s+=d+1;
  return 64*(s+1)*(s+1);
}

// The tape here has ten extra cells on either side beyond the time bound.
// Missing label b is identified with a and every incident edge follows suit.
bool pass(const Table& table, int a, int b, const Sample& example, bool exact) {
  int start=limit(example)+10;
  int h=start, q=example.digits.empty()?22:2;
  if (q==b) q=a;
  Tape tape=encode(example.digits,h,start);
  Tape expected=encode(example.expected,start-2,start);
  int end=exact?example.moves:limit(example);
  for (int i=0;i<end;++i) {
    auto action=table[q][tape[h]];
    tape[h]=action.write;
    q=action.target;
    h+=action.direction;
    if ((!exact || i+1==end) && q==(b==2?a:2) && h==start-2 && tape==expected)
      return true;
  }
  return false;
}

int main(int argc,char **argv) {
  bool exact=argc==3 && std::string(argv[2])=="--exact";
  if (argc!=2 && !exact) throw std::runtime_error("Expected path to Guard25.tm [--exact]");
  Table base=read_table(argv[1]);
  std::vector<int> word;
  int total=0;
  for (auto& test:tests) {
    if (test.digits!=word) throw std::runtime_error("Boundary discontinuity");
    word=test.expected;
    total+=test.moves;
    if (test.moves>limit(test) || !pass(base,-1,-1,test,true))
      throw std::runtime_error("Baseline check failed");
  }
  std::cout<<"Baseline steps "<<total<<"\n";
  std::vector<unsigned> passed(tests.size()+1);
  for (int a=0;a<25;++a) for (int b=a+1;b<25;++b) {
    Table table=base;
    for (auto& row:table) for(auto& edge:row) if(edge.target==b) edge.target=a;
    std::vector<Arm> edges;
    for (int w:{0,1}) for(int d:{-1,1}) for (int q=0;q<25;++q)
      if (q!=b) edges.push_back({w,d,q});
    for (auto zero:edges) for(auto one:edges) {
      table[a]={zero,one};
      ++passed[0];
      int k=0;
      for (auto& test:tests) {
        if (!pass(table,a,b,test,exact)) break;
        ++passed[++k];
      }
      if (k==int(tests.size())) {
        std::cout<<"Survivor "<<a<<" + "<<b<<"  ";
        for(auto arm:table[a]) std::cout<<arm.write<<(arm.direction<0?"L":"R")<<arm.target<<" ";
        std::cout<<"\n";
      }
    }
  }
  for (unsigned i=0;i<passed.size();++i) std::cout<<"Pass first "<<i<<" samples: "<<passed[i]<<"\n";
  if (passed.front()!=2764800 || passed.back()!=0) throw std::runtime_error("Unexpected result");
}
