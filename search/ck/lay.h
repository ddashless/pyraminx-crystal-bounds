// Separate check of the linked stages. Uses only ck/moves.txt (from the solid built in space), the chain, and word lists. Adapted from this project's Tuttminx check.
#pragma once
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <sys/mman.h>
namespace ck{
using namespace std;typedef unsigned char u8;typedef uint32_t u32;typedef uint64_t u64;typedef array<u8,120> Perm; // p[location]=new location
struct Moves{vector<Perm> p;Moves(){ifstream f("ck/moves.txt");int x;while(f>>x){Perm q;q[0]=x;for(int i=1;i<120;i++){f>>x;q[i]=x;}p.push_back(q);}if(p.size()!=48)abort();}};
inline Moves&MM(){static Moves m;return m;}
inline Perm then(const Perm&a,const Perm&b){Perm r;for(int i=0;i<120;i++)r[i]=b[a[i]];return r;} // a first, then b
inline int piece(int x){return x<60?x/3:20+(x-60)/2;} // stickers 0-59: corners, 60-119: edges
struct Chunk{vector<int> pt;vector<vector<int>> val;vector<int> mul;vector<int> rk;vector<array<u8,16>> tup;u32 n=0;}; // tup: locations
// S, T: pieces finished before and after the stage. One sticker of each new piece is followed. If no piece of a kind is left, the last one is left out (its place follows from the others).
struct Lay{u64 S,T;vector<Chunk> ch;int k=0;vector<u64> mul;u64 N=1,start=0;
  Lay(u64 S_,u64 T_,int lim=250000):S(S_),T(T_){for(int ty=0;ty<2;ty++){int lo=ty?60:0,w=ty?2:3;vector<int> fr;bool left=false;
      for(int i=lo;i<lo+60;i+=w)if(!(S>>piece(i)&1)){if(T>>piece(i)&1)fr.push_back(i);else left=true;}
      if(!left&&!fr.empty())fr.pop_back();
      vector<int> v;for(int j=lo;j<lo+60;j++)if(!(S>>piece(j)&1))v.push_back(j);
      size_t i=0;while(i<fr.size()){Chunk c;double z=1;while(i<fr.size()){double q=z*(v.size()-(double)c.pt.size()*w);if(!c.pt.empty()&&q>lim)break;z=q;c.pt.push_back(fr[i++]);c.val.push_back(v);}
        int m=c.pt.size();c.mul.assign(m,1);long raw=1;for(int j=m-1;j>=0;j--){c.mul[j]=raw;raw*=v.size();}if(raw>2000000000l)abort();c.rk.assign(raw,-1);
        array<u8,16> t{};function<void(int,long)> rec=[&](int j,long q){if(j==m){c.rk[q]=c.n++;c.tup.push_back(t);return;}for(size_t e=0;e<v.size();e++){bool bad=false;for(int l=0;l<j;l++)if(piece(t[l])==piece(v[e]))bad=true;if(bad)continue;t[j]=v[e];rec(j+1,q+(long)e*c.mul[j]);}};rec(0,0);
        k+=m;ch.push_back(c);}}
    mul.assign(ch.size(),1);for(int c=ch.size()-1;c>=0;c--){mul[c]=N;N*=ch[c].n;}if(N>=(1ull<<32)){fprintf(stderr,"too big\n");abort();}
    Perm id;iota(id.begin(),id.end(),0);start=index(id);}
  int spot(int,int x)const{return x;}
  u64 index(const Perm&g)const{u64 r=0;for(size_t c=0;c<ch.size();c++){long q=0;for(size_t j=0;j<ch[c].pt.size();j++){int x=g[ch[c].pt[j]];auto&v=ch[c].val[j];auto it=find(v.begin(),v.end(),x);if(it==v.end())return ~0ull;q+=(it-v.begin())*(long)ch[c].mul[j];}if(ch[c].rk[q]<0)return ~0ull;r+=ch[c].rk[q]*mul[c];}return r;}
};
}
