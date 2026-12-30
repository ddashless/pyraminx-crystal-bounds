# cmp.py turns.out moves.txt: are the 48 turns that hold one corner still the same as in the C++ programs?
import json,sys
s=open(sys.argv[1]).read(); D=json.JSONDecoder(); T,i=D.raw_decode(s); R,_=D.raw_decode(s[i:].lstrip())
ring=[[1,2,3,4,5],[0,5,6,7,2],[0,1,7,8,3],[0,2,8,9,4],[0,3,9,10,5],[0,4,10,6,1],[11,7,1,5,10],[11,8,2,1,6],[11,9,3,2,7],[11,10,4,3,8],[11,6,5,4,9],[10,9,8,7,6]]
# C++ numbering, as in geo.h
U=lambda i:1+i%5
L=lambda i:6+i%5
nb=[None]*12
nb[0]=[U(i) for i in range(5)];nb[11]=[L(4-i) for i in range(5)]
for i in range(5):
    nb[U(i)]=[0,U(i-1),L(i),L(i+1),U(i+1)]; nb[L(i)]=[11,L(i+1),U(i),U(i-1),L(i-1)]
cf=[];ef=[]
for a in range(12):
    for k in range(5):
        b,c=nb[a][k],nb[a][(k+1)%5]
        if a<b and a<c: cf.append((a,b,c))
        if a<b: ef.append((a,b))
def cs(f,o):
    for i in range(5):
        if {ring[f][i],ring[f][(i+1)%5]}==o: return 5*f+i
mp=[]
for c in cf:
    for k in range(3): mp.append(cs(c[k],set(c)-{c[k]}))
for e in ef:
    for k in range(2): mp.append(60+5*e[k]+ring[e[k]].index(e[1-k]))
assert sorted(mp)==list(range(120))
M=[list(map(int,l.split())) for l in open(sys.argv[2]) if l.strip()]
if len(M[0])!=120: M=[m[-120:] for m in M]
inv=[0]*120
for i,x in enumerate(mp): inv[x]=i
C=[tuple(mp[m[inv[q]]] for q in range(120)) for m in M]
comp=lambda a,b:tuple(b[a[q]] for q in range(120)) # a then b
idp=tuple(range(120))
def pw(a,k):
    r=idp
    for _ in range(k): r=comp(r,a)
    return r
c0=[c for c in range(20) if cf[c][0]==9 and cf[c][1]+cf[c][2]==21][0]; hold=mp[3*c0]
H={}
for f in range(12):
    assert pw(tuple(T[f]),5)==idp and pw(tuple(R[f]),5)==idp and sorted(R[f])==list(range(120))
    for k in range(1,5):
        t=pw(tuple(T[f]),k)
        if T[f][hold]!=hold: t=comp(t,pw(tuple(R[f]),5-k))
        H[t]=(f,k)
print(len(H),len(set(C)),set(C)==set(H))
