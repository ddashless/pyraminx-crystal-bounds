# Checks that the logs of both programs cover the stages and agree. It does not repeat the search. Run from this folder.
import re,math
C=open('../search/c1.txt').read().split(); assert len(C)==10 and int(C[-1],16)==2**50-1
t=open('logs/recheck.log').read()
last=re.search(r'^CHECKED last (\w+) states (\d+) V max (\d+)',t,re.M)
ck={a:(b,int(s),int(v)) for a,b,s,v in re.findall(r'^CHECKED (\w+) (\w+) states (\d+) V \d+\.\.(\d+)',t,re.M) if a!='last'}   # the last check of a stage counts
one={a:(b,int(s),int(v)) for f in ('links','top161','top161b') for a,b,s,v in re.findall(r'^VJOIN (\w+) (\w+) \w+ states (\d+) walks \S+ V \d+\.\.(\d+)',open(f'logs/{f}.log').read(),re.M)}
assert last[1]==C[8] and len(ck)==8 and all(ck[C[i]][0]==C[i+1] for i in range(8))
assert len(one)==7 and all(ck[a]==one[a] for a in one) and C[7] not in one   # the first program's logs of stages 8 and 9 were not kept
p=int(last[2])
for b,s,v in ck.values(): p*=s
assert p==math.factorial(30)*math.factorial(20)*2**27*3**19//60
i=t.rindex('searched '); assert 'FAILED' not in t and 'not shown 0' in t[i:] and t.rstrip().endswith('ALLDONE')
print('9 stages, sizes multiply to the number of positions, both programs give the same largest values; bound',ck[C[0]][2])
