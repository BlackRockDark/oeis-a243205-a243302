// hyb.cpp that also prints an optimal deletion pattern (X = deleted) in sweep order
// DFS with a cap, then breadth-first if the cap is reached (same recursion as suf.cpp)
// Suffix method, any board given as a vertex order with slots.
// L[t] = least number of deletions in the region {t,...,N-1} so that every remaining component has <= J vertices.
// L[t] is L[t+1] or L[t+1]+1. run(t,B): frontier search from t with empty frontier, keeping states with cost+L[next]<=B.
// usage: suf sq|tri n Jlo Jhi [lim]   lim: stop as soon as L+J > lim is certain
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 K; typedef unsigned long long u64;
int W,J,N; struct V{int slot;vector<int> nb;int clr;}; vector<V> vs;
struct St{unsigned char l[16],s[9];};
static K enc(const St&a){int mp[16]={0};int c=0;K k=0,sz=0;for(int i=0;i<W;i++){int x=a.l[i];if(x){if(!mp[x]){mp[x]=++c;sz|=(K)a.s[x]<<(7*(c-1));}x=mp[x];}k|=(K)x<<(4*i);}return k|(sz<<64);}
static void dec(K k,St&a){for(int i=0;i<W;i++)a.l[i]=(int)(k>>(4*i))&15;K z=k>>64;for(int i=1;i<=8;i++){a.s[i]=(int)z&127;z>>=7;}}
struct H{size_t operator()(K k)const{u64 a=(u64)k,b=(u64)(k>>64);a^=b*0x9E3779B97F4A7C15ULL;a^=a>>32;a*=0xD6E8FEB86659FD93ULL;a^=a>>32;return a;}};
struct Tab{vector<K>k;vector<unsigned char>v;size_t n=0,mask;Tab(size_t c=1<<8){k.assign(c,0);v.assign(c,255);mask=c-1;}
 void put(K x,int c){if(n*10>k.size()*6)grow();size_t h=H()(x)&mask;while(v[h]!=255&&k[h]!=x)h=(h+1)&mask;if(v[h]==255){k[h]=x;v[h]=c;n++;}else if(c<v[h])v[h]=c;}
 void grow(){Tab t(k.size()*2);for(size_t i=0;i<k.size();i++)if(v[i]!=255)t.put(k[i],v[i]);swap(k,t.k);swap(v,t.v);n=t.n;mask=t.mask;}};
size_t peak,tot,totno; vector<int> L;

bool bfs(int t0,int B){size_t my=0;Tab cur;St z;memset(&z,0,sizeof z);cur.put(enc(z),0);
 for(int t=t0;t<N;t++){Tab nx;const V&q=vs[t];int ah=L[t+1];
  for(size_t i=0;i<cur.k.size();i++)if(cur.v[i]!=255){St a;dec(cur.k[i],a);int co=cur.v[i];
   if(co+1+ah<=B){St b=a;b.l[q.slot]=0;if(q.clr>=0)b.l[q.clr]=0;nx.put(enc(b),co+1);}
   if(co+ah<=B){int s=1,f=0;int seen=0;for(int p:q.nb){int x=a.l[p];if(x&&!(seen>>x&1)){seen|=1<<x;s+=a.s[x];if(!f)f=x;}}
    if(s<=J){St b=a;if(!f){int us=0;for(int p=0;p<W;p++)us|=1<<a.l[p];for(f=1;us>>f&1;f++);if(f>8){puts("labels");exit(1);}}
     else for(int p=0;p<W;p++)if(b.l[p]&&(seen>>b.l[p]&1))b.l[p]=f;
     b.l[q.slot]=f;b.s[f]=s;if(q.clr>=0)b.l[q.clr]=0;nx.put(enc(b),co);}}}
  swap(cur,nx);peak=max(peak,cur.n);my+=cur.n;if(!cur.n){tot+=my;totno+=my;return false;}}
 tot+=my;return true;}

char path[400]; vector<Tab> vis; size_t cnt; size_t CAP=20000000; bool capped;
bool dfs(int t,const St&a,int co,int B){ if(t==N){return true;} if(cnt>CAP){capped=true;return false;} K k=enc(a);Tab&T=vis[t];
 size_t h=H()(k)&T.mask;while(T.v[h]!=255&&T.k[h]!=k)h=(h+1)&T.mask;if(T.v[h]!=255&&T.v[h]<=co)return false;T.put(k,co);cnt++;
 St c;dec(k,c);const V&q=vs[t];int ah=L[t+1];
 if(co+ah<=B){int s=1,f=0,seen=0;for(int p:q.nb){int x=c.l[p];if(x&&!(seen>>x&1)){seen|=1<<x;s+=c.s[x];if(!f)f=x;}}
  if(s<=J){St b=c;if(!f){int us=0;for(int p=0;p<W;p++)us|=1<<c.l[p];for(f=1;us>>f&1;f++);if(f>8){puts("labels");exit(1);}}
   else for(int p=0;p<W;p++)if(b.l[p]&&(seen>>b.l[p]&1))b.l[p]=f;
   b.l[q.slot]=f;b.s[f]=s;if(q.clr>=0)b.l[q.clr]=0;if(dfs(t+1,b,co,B)){path[t]=0;return true;}}}
 if(co+1+ah<=B){St b=c;b.l[q.slot]=0;if(q.clr>=0)b.l[q.clr]=0;if(dfs(t+1,b,co+1,B)){path[t]=1;return true;}}
 return false;}
bool run(int t0,int B){vis.assign(N,Tab());cnt=0;capped=false;St z;memset(&z,0,sizeof z);bool r=dfs(t0,z,0,B);if(capped){vis.clear();vis.shrink_to_fit();tot+=cnt;return bfs(t0,B);}tot+=cnt;peak=max(peak,cnt);if(!r)totno+=cnt;return r;}
int main(int ac,char**av){bool sq=string(av[1])=="sq";int n=atoi(av[2]),lo=atoi(av[3]),hi=atoi(av[4]);int lim=ac>5?atoi(av[5]):9999;
 W=n;if(sq)for(int r=0;r<n;r++)for(int c=0;c<n;c++){V v;v.slot=c;v.clr=-1;if(r)v.nb.push_back(c);if(c)v.nb.push_back(c-1);vs.push_back(v);}
 else for(int r=n-1;r>=0;r--)for(int c=0;c<=r;c++){V v;v.slot=c;v.clr=-1;if(r<n-1){v.nb={c,c+1};if(c==r)v.clr=r+1;}if(c)v.nb.push_back(c-1);vs.push_back(v);}
 N=vs.size();
 for(J=lo;J<=hi;J++){auto t0=chrono::steady_clock::now();peak=tot=totno=0;L.assign(N+1,0);bool ex=true;int t;
  for(t=N-1;t>=0;t--){L[t]=run(t,L[t+1])?L[t+1]:L[t+1]+1;if(L[t]+J>=lim&&t>0){ex=false;break;}}
  int f=ex?L[0]:L[t];
  printf("%s n=%d J=%d F%s%d J+F%s%d peak %zu states %zu (refuting %zu) t=%.1f | L",av[1],n,J,ex?"=":">=",f,ex?"=":">=",f+J,peak,tot,totno,chrono::duration<double>(chrono::steady_clock::now()-t0).count());
  for(int i=ex?0:t;i<N;i++)printf(" %d",L[i]);puts("");if(ex){CAP=100000000;vis.assign(N,Tab());cnt=0;St z;memset(&z,0,sizeof z);bool r=dfs(0,z,0,L[0]);printf("W %d ",r);for(int i=0;i<N;i++)putchar(path[i]?88:45);puts("");}fflush(stdout);}}
