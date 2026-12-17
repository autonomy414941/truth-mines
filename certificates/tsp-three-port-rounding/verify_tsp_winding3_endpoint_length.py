"""Full S6 reachability for every alternating-seam matching sequence."""
from itertools import permutations


def check(condition, label):
    if not condition:
        raise ValueError(label)


def perfect_matchings(items):
    if not items:
        yield ()
        return
    a, *tail = items
    for b in tail:
        for matching in perfect_matchings([v for v in tail if v != b]):
            yield ((a,b),*matching)


def alternating(a, b):
    seen = {0}
    for _ in range(6):
        for x,y in (*a,*b):
            if x in seen or y in seen:
                seen.update((x,y))
    return len(seen)==6


def choices(m):
    for bits in range(8):
        perm=list(range(6))
        for i,(u,v) in enumerate(m):
            if bits & (1 << i):
                perm[u],perm[v]=v,u
        yield perm


def main():
    ms=list(perfect_matchings(list(range(6))))
    ps=list(permutations(range(6)))
    index={p:i for i,p in enumerate(ps)}
    next_matching=[[j for j,b in enumerate(ms) if alternating(a,b)] for a in ms]
    moves=[]
    for m in ms:
        table=[]
        for perm in ps:
            bits=0
            for swap in choices(m):
                bits |= 1 << index[tuple(swap[x] for x in perm)]
            table.append(bits)
        moves.append(table)
    full=(1 << len(ps))-1
    states={(0,moves[0][0])}
    profile=[]
    for depth in range(1,6):
        profile.append(len(states))
        if depth==5:
            break
        new=set()
        for i,reached in states:
            indices=[j for j in range(len(ps)) if reached & (1 << j)]
            for h in next_matching[i]:
                result=0
                for j in indices:
                    result |= moves[h][j]
                if result!=full:
                    new.add((h,result))
        states=new
    check(profile==[1,8,45,88,0],"incorrect reachability counts")
    print("PASS S6 endpoint transport at five factors; four-factor obstruction",profile)


if __name__=="__main__":
    main()
