"""Check the eight specified instances of D(b, l) from statement.md."""

from collections import deque


PAIRS = ((1, 2), (1, 3), (2, 5), (1, 4), (2, 6), (3, 8), (1, 5), (3, 9))


def build_digraph(b, length, k, p):
    stages = range(2)
    sides = range(2 * p)
    heads = range(k)
    chain = range(1, length + 1)
    joints = range(b)
    joint_count = 2 * b * p

    vertices = {}
    for c in stages:
        for q in sides:
            for kind, indices in (("K", heads), ("L", chain), ("O", joints)):
                for index in indices:
                    vertices[c, q, kind, index] = len(vertices)

    arcs = []
    for c in stages:
        for q in sides:
            partner = q ^ 1
            offset = 0
            for i in chain:
                vertex = vertices[c, q, "L", i]
                # A1
                for j in range(i + 1, length - max(0, b - i) + 1):
                    arcs.append((vertex, vertices[c, q, "L", j]))
                # A2
                if i > b:
                    x_i = (i - b - 1) * (i - b) // 2
                    for e in range(i - b):
                        arcs.append((vertex, vertices[c, q, "K", (x_i + e) % k]))
                # A3 and A4
                for h in heads:
                    arcs.append((vertex, vertices[c, partner, "K", h]))
                for g in joints:
                    arcs.append((vertex, vertices[c, q, "O", g]))
                # A8
                d_i = length - i + 1 + max(0, min(b - 1, i - (length - b) - 1))
                for n in range(offset, offset + d_i):
                    side, joint = divmod((b * q + n) % joint_count, b)
                    arcs.append((vertices[1 - c, side, "O", joint], vertex))
                offset += d_i

            for h in heads:
                vertex = vertices[c, q, "K", h]
                # A5, A6 and A7
                for i in chain:
                    arcs.append((vertex, vertices[c, q, "L", i]))
                for e in range(1, k - b + 1):
                    arcs.append((vertex, vertices[c, partner, "K", (h + e) % k]))
                for g in joints:
                    arcs.append((vertex, vertices[c, q, "O", g]))

    return len(vertices), arcs


def check_claim_one(vertex_count, arcs, r):
    indegree = [0] * vertex_count
    outdegree = [0] * vertex_count
    loops = 0
    for tail, head in arcs:
        outdegree[tail] += 1
        indegree[head] += 1
        loops += tail == head

    return {
        "loops": loops,
        "repeated_arcs": len(arcs) - len(set(arcs)),
        "bad_indegrees": sum(degree != r for degree in indegree),
        "bad_outdegrees": sum(degree != r for degree in outdegree),
    }


def cycle_count(vertex_count, arcs):
    # Node 2*v is v_in, and node 2*v + 1 is v_out.
    node_count = 2 * vertex_count
    adjacency = [[] for _ in range(node_count)]
    targets = []
    initial_capacity = bytearray()

    def add_edge(tail, head):
        edge = len(targets)
        adjacency[tail].append(edge)
        adjacency[head].append(edge + 1)
        targets.extend((head, tail))
        initial_capacity.extend((1, 0))

    for vertex in range(vertex_count):
        add_edge(2 * vertex, 2 * vertex + 1)
    for tail, head in arcs:
        add_edge(2 * tail + 1, 2 * head)

    best = 0
    for vertex in range(vertex_count):
        # A source-to-sink path closes a cycle through this vertex.
        # The split edges enforce disjointness at every other vertex.
        source = 2 * vertex + 1
        sink = 2 * vertex
        capacity = initial_capacity.copy()
        flow = 0
        while True:
            parent = [-1] * node_count
            parent[source] = -2
            pending = deque([source])
            while pending and parent[sink] == -1:
                for edge in adjacency[pending.popleft()]:
                    head = targets[edge]
                    if capacity[edge] and parent[head] == -1:
                        parent[head] = edge
                        if head == sink:
                            break
                        pending.append(head)

            if parent[sink] == -1:
                break
            head = sink
            while head != source:
                edge = parent[head]
                capacity[edge] = 0
                capacity[edge ^ 1] = 1
                head = targets[edge ^ 1]
            flow += 1
        best = max(best, flow)

    return best


def main():
    all_passed = True
    for b, length in PAIRS:
        r, remainder = divmod(length * (length + 1) + b * (b - 1), 2 * b)
        if remainder:
            raise ValueError(f"Nonintegral r for b={b}, l={length}")
        k = r - length
        p = (length + 2 * b - 1) // (2 * b)
        bound = max(k + 2 * b, 2 * b * p)

        vertex_count, arcs = build_digraph(b, length, k, p)
        issues = check_claim_one(vertex_count, arcs, r)
        # Keep Claim 1's multiplicities above. If it fails, evaluate Claim 2
        # on the underlying simple digraph and label that value explicitly.
        claim_one_passed = not any(issues.values())
        cycle_arcs = arcs if claim_one_passed else {
            (tail, head) for tail, head in arcs if tail != head
        }
        c = cycle_count(vertex_count, cycle_arcs)
        passed = claim_one_passed and c <= bound
        all_passed &= passed

        details = ""
        if not claim_one_passed:
            counts = ", ".join(f"{name}={count}" for name, count in issues.items())
            details = f" (Claim 1: {counts}; c for underlying simple digraph)"
        status = "OK" if passed else "FAILED"
        print(f"b={b} l={length} r={r} vertices={vertex_count} bound={bound} c={c} "
              f"{status}{details}")

    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
