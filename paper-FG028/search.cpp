#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
static constexpr int Q=27,N=757,W=12;
int add[Q][Q], mul[Q][Q], neg[Q], inv[Q];
using Point=array<int,3>;
using Mat=array<int,9>;
using Set=array<uint64_t,W>;
int indexPt[Q*Q*Q];vector<Point> points;
mt19937_64 rng(20261224);
int raw(Point p){return (p[0]*Q+p[1])*Q+p[2];}
Point normal(Point p){for(int i=0;i<3;i++)if(p[i]){int u=inv[p[i]];for(int &x:p)x=mul[x][u];return p;}return p;}
void field(){
 for(int a=0;a<Q;a++)for(int b=0;b<Q;b++){
  int A[3]{a%3,a/3%3,a/9},B[3]{b%3,b/3%3,b/9};
  add[a][b]=(A[0]+B[0])%3+3*((A[1]+B[1])%3)+9*((A[2]+B[2])%3);
  int c[5]{};for(int i=0;i<3;i++)for(int j=0;j<3;j++)c[i+j]+=A[i]*B[j];
  for(int i=4;i>=3;i--){c[i-2]+=c[i];c[i-3]+=c[i];}
  mul[a][b]=c[0]%3+3*(c[1]%3)+9*(c[2]%3);
 }
 for(int a=0;a<Q;a++)for(int b=0;b<Q;b++){if(add[a][b]==0)neg[a]=b;if(mul[a][b]==1)inv[a]=b;}
 for(int x=0;x<Q;x++)for(int y=0;y<Q;y++)for(int z=0;z<Q;z++){
  Point p{x,y,z};if(raw(p)==0)continue;
  if(normal(p)==p){indexPt[raw(p)]=points.size();points.push_back(p);}
 }
 if(points.size()!=N){cerr<<"bad field"<<endl;exit(1);}
}
int dot(Point a,Point b){return add[add[mul[a[0]][b[0]]][mul[a[1]][b[1]]]][mul[a[2]][b[2]]];}
int det(Mat m){
 int a=mul[m[0]][add[mul[m[4]][m[8]]][neg[mul[m[5]][m[7]]]]];
 int b=mul[m[1]][add[mul[m[3]][m[8]]][neg[mul[m[5]][m[6]]]]];
 int c=mul[m[2]][add[mul[m[3]][m[7]]][neg[mul[m[4]][m[6]]]]];
 return add[add[a][neg[b]]][c];
}
Set make(Mat m){
 Set s{};
 for(int a=0;a<3;a++)for(int w=0;w<9;w++)for(int b=0;b<3;b++){
  if(a==0&&w==0&&b==0)continue;
  Point p{};for(int i=0;i<3;i++)p[i]=dot({m[3*i],m[3*i+1],m[3*i+2]},{a,w,b});
  int id=indexPt[raw(normal(p))];s[id/64]|=1ULL<<(id%64);
 }
 int c=0;for(auto x:s)c+=__builtin_popcountll(x);if(c!=37){cerr<<"bad set "<<c<<endl;exit(1);}return s;
}
bool disj(const Set&a,const Set&b){for(int i=0;i<W;i++)if(a[i]&b[i])return false;return true;}
struct Hash{size_t operator()(const Set&s)const{size_t h=0;for(auto x:s)h=(h*0x9e3779b97f4a7c15ULL)^x;return h;}};
vector<Set> pool; vector<Mat> mats;vector<int> best;
void record(const vector<int>&cl){if(cl.size()<=best.size())return;best=cl;cerr<<"best "<<cl.size()+1<<endl;
 cout<<"size "<<cl.size()+1<<endl;cout<<"1 0 0 0 1 0 0 0 1\n";for(int i:cl){for(int x:mats[i])cout<<x<<' ';cout<<'\n';}cout<<flush;
}
vector<int> compatible(const vector<int>&cand,int j){vector<int>r;r.reserve(cand.size()/6+1);for(int i:cand)if(i!=j&&disj(pool[i],pool[j]))r.push_back(i);return r;}
int greedyPick(const vector<int>&cand,int tries){int bestj=cand[rng()%cand.size()],bestd=-1;int lim=min<int>(tries,cand.size());for(int z=0;z<lim;z++){
 int j=cand[rng()%cand.size()], cnt=0;for(int i:cand)if(i!=j&&disj(pool[i],pool[j]))cnt++;if(cnt>bestd){bestd=cnt;bestj=j;}
 }return bestj;}
int main(int argc,char**argv){
 int want=argc>1?atoi(argv[1]):30000, restarts=argc>2?atoi(argv[2]):5000; if(argc>3)rng.seed(atoll(argv[3]));
 field();Set root=make({1,0,0,0,1,0,0,0,1});unordered_set<Set,Hash> seen;seen.reserve(want*2);
 while(int(pool.size())<want){Mat m{};for(int&i:m)i=rng()%Q;if(!det(m))continue;Set s=make(m);if(!disj(root,s)||!seen.insert(s).second)continue;pool.push_back(s);mats.push_back(m);if(pool.size()%10000==0)cerr<<"pool "<<pool.size()<<endl;}
 vector<int> all(want);for(int i=0;i<want;i++)all[i]=i;
 for(int r=0;r<restarts;r++){
   vector<int> cl,cand=all;
   while(!cand.empty()){
    int j=greedyPick(cand, cand.size()>10000?4: cand.size()>1000?12:40);
    cl.push_back(j);cand=compatible(cand,j);
    record(cl);
   }
   if(r%100==0)cerr<<"restart "<<r<<" best "<<best.size()+1<<endl;
 }
}
