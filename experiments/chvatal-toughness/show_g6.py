import sys
def g6(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63
        bits+= [(v>>(5-i))&1 for i in range(6)]
    E=[];k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: E.append((i,j))
            k+=1
    return n,E
for s in sys.argv[1:]:
    n,E=g6(s); adj={i:[] for i in range(n)}
    for i,j in E: adj[i].append(j); adj[j].append(i)
    print(s,n,len(E)); 
    for i in range(n): print(' ',i,adj[i])
