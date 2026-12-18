def parse_g6(s):
    s=s.strip()
    if s.startswith('>>graph6<<'): s=s[10:]
    data=[ord(c)-63 for c in s]
    if data[0]<63: n=data[0]; data=data[1:]
    else: n=(data[1]<<12)|(data[2]<<6)|data[3]; data=data[4:]
    bits=[]
    for x in data:
        for k in range(5,-1,-1): bits.append((x>>k)&1)
    E=[]; idx=0
    for j in range(1,n):
        for i in range(j):
            if bits[idx]: E.append((i,j))
            idx+=1
    return n,E
