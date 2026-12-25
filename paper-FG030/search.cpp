#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
mt19937_64 rng(20261224);
int score(const vector<int>&S,const vector<vector<int>>&cover,int N){vector<int>c(N);for(auto s:S)for(auto x:cover[s])c[x]++;return count(c.begin(),c.end(),0);}
int main(int argc,char**argv){
 int n=argc>1?atoi(argv[1]):9,target=argc>2?atoi(argv[2]):39,R=argc>3?atoi(argv[3]):100,steps=argc>4?atoi(argv[4]):100000;
 if(argc>5)rng.seed(atoll(argv[5]));int N=1<<n;
 vector<vector<int>>cover(N),inverse(N);for(int s=0;s<N;s++)for(int x=s;;x=(x-1)&s){if(__builtin_popcount(unsigned(s^x))<=2){cover[s].push_back(x);inverse[x].push_back(s);}if(!x)break;}
 vector<int>seed;
 if(n==9)seed={15,18,49,76,122,125,159,174,184,191,211,212,229,235,239,254,285,299,300,318,337,342,351,354,359,379,386,389,431,435,436,446,457,462,475,494,501,503,504,509,511};
 int best=N+1;vector<int>bestv;
 for(int r=0;r<R;r++){
  vector<int>S=seed,c(N),w(N,1);vector<bool>selected(N);vector<int>tabu(N,-1000);
  if(S.empty()){
   S.push_back(N-1);vector<bool>cov(N);for(int x:cover[N-1])cov[x]=true;
   while(count(cov.begin(),cov.end(),false)){
    int best=-1,bc=0;for(int i=0;i<N;i++){int gain=0;for(int x:cover[i])gain+=!cov[x];if(gain>bc||(gain==bc&&rng()%2)){best=i;bc=gain;}}
    S.push_back(best);for(int x:cover[best])cov[x]=true;
   }
  }
  if(!bestv.empty()&&r%3==0)S=bestv;
  while(int(S.size())>target){int j=rng()%S.size();if(S[j]==N-1)continue;S.erase(S.begin()+j);}
  while(int(S.size())<target){int j=rng()%N;if(find(S.begin(),S.end(),j)==S.end())S.push_back(j);}
  for(int s:S){selected[s]=true;for(int x:cover[s])c[x]++;}
  auto remove=[&](int s){selected[s]=false;for(int x:cover[s])c[x]--;};
  auto add=[&](int s){selected[s]=true;for(int x:cover[s])c[x]++;};
  int lastBest=0;
  for(int t=0;t<steps;t++){
   vector<int>bad;for(int x=0;x<N;x++)if(!c[x])bad.push_back(x);
   if(int(bad.size())<best){best=bad.size();bestv=S;lastBest=t;cerr<<"best "<<best<<" restart "<<r<<" step "<<t<<endl;cout<<"bad "<<best<<endl;sort(bestv.begin(),bestv.end());for(int s:bestv)cout<<s<<' ';cout<<endl;if(best==0)return 0;}
   int x=bad[rng()%bad.size()];int bestDelta=100000000,bs=-1,bj=-1, ties=0;
   for(int s:inverse[x])if(!selected[s]){
    int gain=0;for(int y:cover[s])if(!c[y])gain+=w[y];
    add(s);
    for(int j=0;j<int(S.size());j++)if(S[j]!=N-1){int out=S[j];if(tabu[out]>t&&rng()%15)continue;int loss=0;for(int y:cover[out])if(c[y]==1)loss+=w[y];int delta=loss-gain;if(delta<bestDelta){bs=s;bj=j;bestDelta=delta;ties=1;}else if(delta==bestDelta&&rng()%++ties==0){bs=s;bj=j;}}
    remove(s);
   }
   if(bs<0){for(int &v:tabu)v=-1000;continue;}
   int out=S[bj];remove(out);add(bs);S[bj]=bs;tabu[bs]=t+4+rng()%14;
   if(bestDelta>=0)for(int y:bad)w[y]++;
   if(t%1000==999){int mx=*max_element(w.begin(),w.end());if(mx>1000)for(int &v:w)v=max(1,v/2);}
   if(t-lastBest>25000&&t%2000==0){for(int &v:w)v=max(1,v/2);lastBest=t;}
  }
  if(r%10==0)cerr<<"restart "<<r<<" best "<<best<<endl;
 }
}
