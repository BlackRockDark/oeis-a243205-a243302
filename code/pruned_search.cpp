// Integrity of the n x n board: the suffix search of suffix_search.cpp with one more cut-off rule (Lemma 4 in proof.md):
// a state is dropped when another state with the same kept slots and the same grouping has no larger piece and no larger cost.
// States are grouped by the set of kept slots, so the groups can be handled by separate threads.
// L[t] = least number of deletions in {t..N-1} (row by row) so that every remaining piece has <= J points.
//
// build: g++ -O3 -march=native -pthread pruned_search.cpp -o pruned_search
// usage: pruned_search n J T [beam]      stops when L[t]+J >= T; n <= 12, J <= 63
//        NT=8 pruned_search ...          number of threads (default 4)
//        WIT=out.txt pruned_search ...   prints a pattern with L[0] deletions; out.txt = saved output of an exact run
//        REF=out.txt pruned_search ...   repeats only the searches at the steps where L rises
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
using namespace std; typedef unsigned long long u64; typedef unsigned char u8;
int n,J,N,T,NT=4; size_t BEAM=300;
// key: bits 0..20 labels of runs (3 bits each, first appearance order), bits 21..62 sizes (6 bits each, size of label 1,2,..)
struct Grp{vector<u64>k;vector<u8>c;};
struct HT{vector<u64>k;vector<u8>v;size_t n=0,mask=0;
 void init(size_t want){size_t c=256;while(c<want*2)c*=2;if(k.size()!=c){k.assign(c,0);v.assign(c,255);}else fill(v.begin(),v.end(),255);mask=c-1;n=0;}
 static u64 h(u64 x){x^=x>>31;x*=0xD6E8FEB86659FD93ULL;x^=x>>32;return x;}
 void put(u64 x,u8 c){if(n*10>k.size()*6){HT t;t.init(k.size());for(size_t i=0;i<k.size();i++)if(v[i]!=255)t.put(k[i],v[i]);swap(k,t.k);swap(v,t.v);mask=t.mask;n=t.n;}
  size_t i=h(x)&mask;while(v[i]!=255&&k[i]!=x)i=(i+1)&mask;if(v[i]==255){k[i]=x;v[i]=c;n++;}else if(c<v[i])v[i]=c;}};
// runs for a mask with kink after slot kk (kk=-1 or n-1 : none)
struct Runs{int r;int8_t id[16];};
static Runs mkruns(int m,int kk){Runs R;R.r=0;for(int i=0;i<n;i++){R.id[i]=-1;if(m>>i&1){if(i&&(m>>(i-1)&1)&&i-1!=kk)R.id[i]=R.id[i-1];else R.id[i]=R.r++;}}return R;}
struct Work{HT h[2];vector<pair<u64,u64>> srt;vector<u64> kept;};
static const u64 G=0x4040404040404040ULL>>0; // 8 fields of 8 bits (7 sizes + cost)
static size_t pareto(HT&h,int nr,Grp&out,Work&w,size_t cap,bool&trunc,vector<size_t>&dummy){
 auto&s=w.srt;s.clear();
 for(size_t i=0;i<h.k.size();i++)if(h.v[i]!=255)s.push_back({h.k[i],h.v[i]});
 // sort by labels, then total
 auto tot=[&](u64 k,u64 c){u64 z=k>>21;int q=c;for(int i=0;i<7;i++){q+=z&63;z>>=6;}return q;};
 struct E{u64 a;u64 k;u8 c;};static thread_local vector<E> e;e.clear();e.reserve(s.size());
 for(auto&p:s)e.push_back({((p.first&0x1FFFFF)<<20)|(u64)tot(p.first,p.second),p.first,(u8)p.second});
 sort(e.begin(),e.end(),[](const E&x,const E&y){return x.a<y.a;});
 const u64 GG=0x8080808080808080ULL;
 size_t i=0;vector<u64>&kp=w.kept;static thread_local vector<pair<int,size_t>> all;all.clear();
 size_t st=out.k.size();
 while(i<e.size()){size_t j=i;u64 lab=e[i].k&0x1FFFFF;kp.clear();
  for(;j<e.size()&&(e[j].k&0x1FFFFF)==lab;j++){u64 z=e[j].k>>21,x=e[j].c;for(int q=0;q<7;q++){x|=(z&63)<<(8*(q+1));z>>=6;}
   bool dom=false;size_t m=kp.size();const u64*p=kp.data();u64 xg=x|GG;size_t q=0;
   for(;q+8<=m;q+=8){u64 any=0;for(int r=0;r<8;r++)any|=(((xg-p[q+r])&GG)==GG);if(any){dom=true;break;}}
   if(!dom)for(;q<m;q++)if(((xg-p[q])&GG)==GG){dom=true;break;}
   if(!dom){kp.push_back(x);out.k.push_back(e[j].k);out.c.push_back(e[j].c);}}
  i=j;}
 if(cap&&out.k.size()-st>cap){trunc=true;vector<size_t> id(out.k.size());iota(id.begin(),id.end(),0);auto sc=[&](size_t a){return tot(out.k[a],0)+6*(int)out.c[a];};
  nth_element(id.begin(),id.begin()+cap,id.end(),[&](size_t a,size_t b){return sc(a)<sc(b);});Grp g;for(size_t a=0;a<cap;a++){g.k.push_back(out.k[id[a]]);g.c.push_back(out.c[id[a]]);}out=move(g);}
 return s.size();}
vector<int> L; size_t gen,keptT,peak,refg,refk; vector<vector<Grp>>*KEEP=nullptr;
int run(int t0,int B,size_t cap){ // 1 reached end, 0 refuted, -1 died after truncation
 int M=1<<n;vector<Grp> cur(M),nx(M);cur[0].k.push_back(0);cur[0].c.push_back(0);bool tr=false;
 for(int t=t0;t<N;t++){int c=t%n,ah=L[t+1];int kb=c-1,ka=c; // kink before is between c-1 and c; after between c and c+1
  atomic<int> nxt(0);atomic<size_t> ag(0),ak(0);atomic<bool> at(false);
  auto th=[&](){Work w;vector<size_t> d;size_t lg=0,lk=0;bool lt=false;
   for(;;){int m0=nxt++;if(m0>=M)break;if(m0>>c&1)continue;int m1=m0|1<<c;size_t in=cur[m0].k.size()+cur[m1].k.size();if(!in)continue;
    w.h[0].init(in);w.h[1].init(in);Runs A0=mkruns(m0,ka),A1=mkruns(m1,ka);
    for(int up=0;up<2;up++){int m=up?m1:m0;Grp&g=cur[m];Runs R=mkruns(m,kb);
     // run index -> slot representatives
     int rs=R.r;int upr=up?R.id[c]:-1,lf=(c&&(m>>(c-1)&1))?R.id[c-1]:-1;
     // new run -> old run mapping (delete): each new run in A0 consists of slots; take first slot's old run
     int8_t f0[8],f1[8];for(int i=0;i<n;i++){if(A0.id[i]>=0)f0[A0.id[i]]=R.id[i];if(A1.id[i]>=0){int x=A1.id[i];if(i==c){if(!(c&&lf>=0))f1[x]=-1;}else f1[x]=R.id[i];}}
     // when c joins left run, f1 of that run = old run of c-1 ; mark new cell's run
     int newrun=A1.id[c];if(lf>=0)f1[newrun]=lf;
     // runs joined across old kink are not joined until merge; slots c-1 | c separate in old; after: c+1.. separate from c
     for(size_t i=0;i<g.k.size();i++){u64 k=g.k[i];int co=g.c[i];int lb[9],sz[9];for(int r=0;r<rs;r++)lb[r]=k>>(3*r)&7;for(int q=1;q<=7;q++)sz[q]=(k>>(21+6*(q-1)))&63;
      if(co+1+ah<=B){int mp[9]={0},z=0;u64 o=0;for(int r=0;r<A0.r;r++){int x=lb[(int)f0[r]];if(!mp[x]){mp[x]=++z;o|=(u64)sz[x]<<(21+6*(z-1));}o|=(u64)mp[x]<<(3*r);}w.h[0].put(o,co+1);}
      if(co+ah<=B){int a=upr>=0?lb[upr]:0,b=lf>=0?lb[lf]:0;int s=1+(a?sz[a]:0)+((b&&b!=a)?sz[b]:0);if(s<=J){int mp[9]={0},z=0;u64 o=0;int nl=0;
        for(int r=0;r<A1.r;r++){int y;if(r==newrun){y=0;}else{int x=lb[(int)f1[r]];y=(x==a||x==b)?0:x;}
         if(y==0){if(!nl){nl=++z;o|=(u64)s<<(21+6*(z-1));}o|=(u64)nl<<(3*r);}else{if(!mp[y]){mp[y]=++z;o|=(u64)sz[y]<<(21+6*(z-1));}o|=(u64)mp[y]<<(3*r);}}
        w.h[1].put(o,co);}}}
     Grp().k.swap(g.k);Grp().c.swap(g.c);}
    lg+=pareto(w.h[0],0,nx[m0],w,cap,lt,d);lg+=pareto(w.h[1],0,nx[m1],w,cap,lt,d);nx[m0].k.shrink_to_fit();nx[m0].c.shrink_to_fit();nx[m1].k.shrink_to_fit();nx[m1].c.shrink_to_fit();
    lk+=nx[m0].k.size()+nx[m1].k.size();}
   ag+=lg;ak+=lk;if(lt)at=true;};
  vector<thread> v;for(int i=0;i<NT;i++)v.emplace_back(th);for(auto&x:v)x.join();
  if(KEEP){vector<Grp> cp(nx);KEEP->push_back(cp);}
  if(at)tr=true;gen+=ag;keptT+=ak;peak=max(peak,(size_t)ak);swap(cur,nx);
  if(getenv("V")&&!cap)fprintf(stderr,"  t=%d gen %zu kept %zu\n",t,(size_t)ag,(size_t)ak);
  if(!ak)return tr?-1:0;}
 return 1;}

// slow slot-level step used only for tracing back; returns false if not allowed
static bool step(int m,u64 k,int t,bool keep,int&m2,u64&k2){int c=t%n;Runs R=mkruns(m,c-1);int lab[16]={0},sz[9]={0};
 for(int i=0;i<n;i++)if(R.id[i]>=0)lab[i]=k>>(3*R.id[i])&7;for(int q=1;q<=7;q++)sz[q]=(k>>(21+6*(q-1)))&63;
 if(!keep){lab[c]=0;m2=m&~(1<<c);}else{int a=lab[c],b=c?lab[c-1]:0;int s=1+(a?sz[a]:0)+(b&&b!=a?sz[b]:0);if(s>J)return false;for(int i=0;i<n;i++)if(lab[i]&&(lab[i]==a||lab[i]==b))lab[i]=8;lab[c]=8;sz[8]=s;m2=m|1<<c;}
 Runs A=mkruns(m2,c);int mp[9]={0},z=0;k2=0;int last=-1;for(int i=0;i<n;i++)if(A.id[i]>last){last=A.id[i];int x=lab[i];if(!mp[x]){mp[x]=++z;k2|=(u64)sz[x]<<(21+6*(z-1));}k2|=(u64)mp[x]<<(3*last);}return true;}
static void witness(int F){vector<vector<Grp>> K;KEEP=&K;int r=run(0,F,BEAM);KEEP=nullptr;if(r!=1){puts("no witness in beam");return;}
 string p(N,'?');int m=-1;u64 k=0;int co=999;for(int q=0;q<(1<<n);q++)for(size_t i=0;i<K[N-1][q].k.size();i++)if(K[N-1][q].c[i]<co){co=K[N-1][q].c[i];m=q;k=K[N-1][q].k[i];}
 for(int t=N-1;t>=0;t--){int c=t%n;bool keep=m>>c&1,ok=false;int pc=co-(keep?0:1);p[t]=keep?'-':'X';
  if(t==0){break;}
  for(int up=0;up<2&&!ok;up++){int q=(m&~(1<<c))|(up<<c);Grp&g=K[t-1][q];for(size_t i=0;i<g.k.size();i++)if(g.c[i]==pc){int m2;u64 k2;if(step(q,g.k[i],t,keep,m2,k2)&&m2==m&&k2==k){m=q;k=g.k[i];co=pc;ok=true;break;}}}
  if(!ok){printf("trace failed at %d\n",t);return;}}
 printf("W n=%d J=%d F=%d %s\n",n,J,F,p.c_str());}
int main(int ac,char**av){n=atoi(av[1]);J=atoi(av[2]);T=atoi(av[3]);if(ac>4)BEAM=atoi(av[4]);if(getenv("NT"))NT=atoi(getenv("NT"));N=n*n;L.assign(N+1,0);
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};int t;bool full=true;
 if(getenv("WIT")||getenv("REF")){ifstream f(getenv("WIT")?getenv("WIT"):getenv("REF"));string a,l;getline(f,l);l=l.substr(l.find("| t0=")+5);stringstream q(l);int s0;q>>s0>>a;for(int i=s0;i<=N;i++)q>>L[i];for(int i=0;i<s0;i++)L[i]=L[s0];
  if(getenv("WIT")){witness(L[0]);return 0;}
  size_t rg=0,rk=0;int bad=0,cnt=0;for(int i=N-1;i>=0;i--)if(L[i]>L[i+1]){gen=keptT=0;int r=run(i,L[i+1],0);if(r||L[i]!=L[i+1]+1)bad++;rg+=gen;rk+=keptT;cnt++;}
  printf("REF n=%d J=%d F>=%d runs %d bad %d gen %zu kept %zu peak %zu t=%.1f\n",n,J,L[0],cnt,bad,rg,rk,peak,el());return bad;}
 for(t=N-1;t>=0;t--){int r=run(t,L[t+1],BEAM);if(r<0)r=run(t,L[t+1],0);L[t]=r?L[t+1]:L[t+1]+1;
  if(getenv("V")||L[t]>L[t+1])fprintf(stderr,"J=%d t=%d L=%d %.1fs gen %zu kept %zu peak %zu\n",J,t,L[t],el(),gen,keptT,peak);
  if(L[t]+J>=T&&t>0){full=false;break;}}
 int f=full?L[0]:L[t];printf("sq n=%d J=%d F%s%d J+F%s%d gen %zu kept %zu peak %zu t=%.1f | t0=%d L",n,J,full?"=":">=",f,full?"=":">=",f+J,gen,keptT,peak,el(),full?0:t);for(int i=full?0:t;i<=N;i++)printf(" %d",L[i]);puts("");}
