// conv S T oldfile newfile : renumbers a value table of the main program into the check's numbering. Not trusted: a wrong table can only make the check fail.
#include "../stage.h"
#include "lay.h"
int main(int c,char**v){u64 S=strtoul(v[1],0,16),T=strtoul(v[2],0,16);setenv("CAP","1",1);unsetenv("WORK");Table A(S,T);ck::Lay L(S,T);FILE*f=fopen(v[3],"rb");u64 h[2];if(!f||fread(h,8,2,f)!=2||h[0]!=A.N)abort();u8*d=big<u8>(A.N);for(u64 i=0;i<A.N;){u64 n=fread(d+i,1,min<u64>(A.N-i,1<<28),f);if(!n)abort();i+=n;}fclose(f);
  u8*o=big<u8>(L.N);par(L.N,65536,[&](u64 a,u64 b,int){int loc[120];for(u64 r=a;r<b;r++){for(size_t i=0;i<L.ch.size();i++){auto&t=L.ch[i].tup[r/L.mul[i]%L.ch[i].n];for(size_t j=0;j<L.ch[i].pt.size();j++)loc[L.ch[i].pt[j]]=t[j];}
      u64 id=0;bool ok=true;for(int j=0;j<A.k&&ok;j++){auto&q=A.st.c[j];long k=0;for(auto&s:q.sub){int l=s.pos[loc[s.t]];if(l<0){ok=false;break;}k=k*s.n+l;}if(!ok)break;int w=q.rk[k];if(w<0)ok=false;id+=A.mul[j]*w;}o[r]=ok&&d[id]<250?d[id]:255;}});
  f=fopen(v[4],"wb");h[0]=L.N;fwrite(h,8,2,f);for(u64 i=0;i<L.N;)i+=fwrite(o+i,1,min<u64>(L.N-i,1<<28),f);fclose(f);printf("conv %s %s old %llu new %llu base %llu\n",v[1],v[2],(unsigned long long)A.N,(unsigned long long)L.N,(unsigned long long)h[1]);}
