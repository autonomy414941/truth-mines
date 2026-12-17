"""Check aligned unequal ladder states and their indefinite extension."""
from argparse import ArgumentParser
from pathlib import Path
import json


def require(predicate, message):
    if not predicate:
        raise ValueError(message)


def local_edges(r, d):
    return ([(i, (i+1)%d) for i in range(d)]
            + [(d+i, d+(i+1)%d) for i in range(d)]
            + [((i+1)%r if i < r else i, d+i) for i in range(d)])


def snake_row(r, d):
    edges = local_edges(r,d)
    path = list(range(r+1))
    for i in range(r,d):
        if i % 2:
            path.append(d+i)
            if i+1 < d:
                path.append(d+i+1)
        else:
            path.append(i)
            if i+1 < d:
                path.append(i+1)
    path.extend(d+i for i in range(r))
    require(len(set(path)) == len(path) == 2*d, "snake spans block")
    index = {frozenset(e):j for j,e in enumerate(edges)}
    row = [0]*(3*d)
    for a,b in zip(path,path[1:]):
        row[index[frozenset((a,b))]] += 1
    row[2*d+r-1] += 1
    return row


def check_local(r, d, row):
    roots = list(range(2*d))
    deg = [0]*(2*d)

    def root(i):
        while roots[i] != i:
            i = roots[i]
        return i

    selected = [j for j in range(r) if row[2*d+j]]
    require(len(selected) == 1 and row[2*d+selected[0]] == 1,
            "thin connector")
    j = selected[0]
    for i, ((a,b),c) in enumerate(zip(local_edges(r,d),row)):
        if 2*d <= i < 2*d+r:
            continue
        if c:
            deg[a] += c
            deg[b] += c
            roots[root(a)] = root(b)
    require(len({root(k) for k in range(2*d)}) == 1, "connected block")
    require(all(v>0 and v%2 == (i in ((j+1)%r,d+j))
                for i,v in enumerate(deg)), "block degrees")


def verify(cert, negative):
    require([x["thin"] for x in cert] == [3,5,7,9,11,13], "thin widths")
    denom = 100_000_000
    for case in cert:
        r, d, k = (case[e] for e in ("thin", "vertices_per_side", "gap"))
        require(d == 2*r+2 and r<=k<d-1, "base gap")
        rows = case["rows"]
        require(all(type(x["weight"]) is int and x["weight"]>0 for x in rows)
                and sum(x["weight"] for x in rows)==denom, "weight sum")
        loads = [0]*(3*d)
        ordinary = [0,0]
        snake = 0
        for index, item in enumerate(rows):
            w = item["weight"]
            row = item["copies"][:]
            if negative and r==3 and index==0:
                row[next(i for i,v in enumerate(row) if v)] = 0
            require(len(row)==3*d and all(type(v) is int and 0<=v<=2 for v in row),
                    "state entries")
            check_local(r,d,row)
            for i,n in enumerate(row):
                loads[i] += w*n
            if item["snake"]:
                require(row == snake_row(r,d), "snake template")
                snake += w
            else:
                require(sum(row[2*d+r:])==1, "ordinary thick count")
                for side in (0,1):
                    n=row[side*d+k]
                    require(n>0, "gap deleted")
                    ordinary[side] += w*n
        require(3*r*snake <= 4*denom,"new thick budget")
        for n in ordinary:
            require(3*r*n <= 4*(r-1)*denom,"new B budget")
            require(3*(n+snake) <= 4*denom,"new M budget")
        for i,n in enumerate(loads):
            cap = (4 if i>=2*d else
                   4*(r-1) if (i if i<d else 1-i)%2 else 4*r)
            require(3*r*n <= cap*denom, "base marginal")


def main():
    p = ArgumentParser()
    p.add_argument("--negative",action="store_true")
    args = p.parse_args()
    f = Path(__file__).with_name("unequal_ladder_laws.json")
    verify(json.loads(f.read_text()),args.negative)
    print("PASS six unequal ladder certificates and extension budgets")


if __name__ == "__main__":
    main()
