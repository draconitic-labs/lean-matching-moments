"""Independently enumerate the perfect matchings for every mixed case."""
from pathlib import Path
from collections import Counter
from math import comb
from ast import literal_eval

def entries(A):
    n=len(A)
    rows=sorted(range(n),key=lambda j:A[j].bit_count())
    v=[None]*n
    def rec(d,taken):
        if d==n:
            inv=sum(a>b for i,a in enumerate(v) for b in v[i+1:])
            yield tuple(v),(-1)**inv
            return
        i=rows[d]
        for j in range(n):
            if j not in taken and A[i]&(1<<j):
                v[i]=j
                yield from rec(d+1,taken|{j})
    yield from rec(0,set())

def eval2(A):
    n=len(A);D=n*(n-1)//2
    p,q,r,s=(Counter() for _ in range(4))
    count=0
    for v,sgn in entries(A):
        count+=1
        h=sum(v[1::2])
        a=sum((-1)**(i+1)*i*j for i,j in enumerate(v))
        b=sum((-1)**(i+1)*comb(i,2)*j for i,j in enumerate(v))
        p[h]+=sgn
        q[h]+=sgn*a
        r[h]+=sgn*b
        s[h]+=sgn*a*a
    if any(p.values()):return 0,len(+p)+len(-p)
    if any(q.values()):return 1,len(+q)+len(-q)
    heights=[h for h in p if r[h] or s[h]]
    l=min((1 if r[h] else 2 for h in heights),default=0)
    dim=l-1+sum(1+(2 if s[h] else 1)-l for h in heights)
    for m in range(1,D+1):
        val=m*sum(r[h]*(2*h)**(m-1) for h in heights)
        if m>1:val+=comb(m,2)*sum(s[h]*(2*h)**(m-2) for h in heights)
        if val:return 2,dim,count,m,val
    return 3,dim,count,None,None

def check():
    c=Counter();j=0;total=0
    for n in range(4,13):
        lines=Path(f"a{n}").read_text().splitlines()
        g=lines[-1].split()
        assert g[0]=="total" and len(lines)-1==int(g[-1])
        for line in lines[:-1]:
            A=literal_eval(line[line.index('['):])
            k,d,w,m,v=eval2(A)
            assert len(A)==n and d==int(line.split()[7]) and w==int(line.split()[5]) and k==2
            j+=1
            c[n,m]+=1
            total+=w
            if d>n*(n-1)//2:
                B=[sum((a>>i&1)<<h for h,a in enumerate(A)) for i in range(n)]
                alt=eval2(B)[:2]
                print("large",n,d,m,v,alt,A)
    print("cases",j,"matching lists counted with multiplicity",total)
    print(sorted(c.items()))
if __name__=="__main__":
    check()
