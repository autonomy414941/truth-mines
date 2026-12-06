"""Weight 2 modular symbols for Gamma_0(N), with exact arithmetic.

The module computes H_1(X_0(N), Z) as a lattice with the action of the Hecke
operators T_p (p not dividing N) and of the Atkin-Lehner involutions W_Q.

Method (Manin; see Cremona, "Algorithms for modular elliptic curves", ch. 2):
the relative homology H_1(X_0(N), cusps; Q) is spanned by the Manin symbols
(c:d) in P^1(Z/N), the symbol of g in SL_2(Z) being the path {g(0), g(oo)},
subject to x + x.sigma = 0 and x + x.tau + x.tau^2 = 0.  A general path
{alpha, beta} between cusps is written in Manin symbols with continued
fractions.  Operators act on paths by {alpha, beta} -> {m alpha, m beta}.
"""

from fractions import Fraction
from math import gcd, isqrt


def extended_gcd(a, b):
    """Return (g, x, y) with a*x + b*y == g == gcd(a, b) >= 0."""
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if a < 0:
        a, x0, y0 = -a, -x0, -y0
    return a, x0, y0


def prime_factors(n):
    factors, p = [], 2
    while p * p <= n:
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        factors.append(n)
    return factors


def exact_prime_powers(n):
    """The prime powers q with q exactly dividing n."""
    return [p ** valuation(n, p) for p in prime_factors(n)]


def valuation(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def is_prime(n):
    return n > 1 and all(n % p for p in range(2, isqrt(n) + 1))


def projective_line(level):
    """Representatives of P^1(Z/level) and the map from pairs to their index."""
    units = [u for u in range(1, level + 1) if gcd(u, level) == 1]
    index, representatives = {}, []
    for c in range(level):
        for d in range(level):
            if gcd(gcd(c, d), level) != 1 or (c, d) in index:
                continue
            for u in units:
                index[(u * c % level, u * d % level)] = len(representatives)
            representatives.append((c, d))
    return representatives, index


def lift_to_sl2(c, d, level):
    """A matrix (a, b, c', d') of determinant 1 with (c', d') = (c, d) mod level."""
    c, d = c % level, d % level
    if c == 0:
        return (1, 0, 0, 1)
    t = d if d else level
    while gcd(c, t) != 1:
        t += level
    _, x, y = extended_gcd(t, c)
    return (x, -y, c, t)


def path_from_zero(numerator, denominator):
    """Bottom rows of the matrices whose Manin symbols add up to {0, u/v}."""
    rows = [(0, 1)]
    if denominator == 0:
        return rows
    if denominator < 0:
        numerator, denominator = -numerator, -denominator
    q_before, q_last = 1, 0
    a, b, step = numerator, denominator, 0
    while b:
        t = a // b
        q_next = t * q_last + q_before
        rows.append((-q_next if step % 2 == 0 else q_next, q_last))
        q_before, q_last = q_last, q_next
        a, b = b, a - t * b
        step += 1
    return rows


def moebius(matrix, cusp):
    a, b, c, d = matrix
    u, v = cusp
    return (a * u + b * v, c * u + d * v)


def rational_nullspace(rows, columns):
    """A basis of {x in Q^columns : row . x = 0 for every row}."""
    matrix = [[Fraction(x) for x in row] for row in rows]
    pivots, rank = [], 0
    for col in range(columns):
        pivot = next((i for i in range(rank, len(matrix)) if matrix[i][col]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        scale = matrix[rank][col]
        matrix[rank] = [x / scale for x in matrix[rank]]
        for i in range(len(matrix)):
            if i != rank and matrix[i][col]:
                factor = matrix[i][col]
                matrix[i] = [x - factor * y for x, y in zip(matrix[i], matrix[rank])]
        pivots.append(col)
        rank += 1
    basis = []
    for free in (c for c in range(columns) if c not in pivots):
        vector = [Fraction(0)] * columns
        vector[free] = Fraction(1)
        for row, col in enumerate(pivots):
            vector[col] = -matrix[row][free]
        basis.append(vector)
    return basis


def integer_kernel(rows, columns):
    """A basis of the lattice {x in Z^columns : row . x = 0 for every row}."""
    width = len(rows)
    work = [
        [rows[i][j] for i in range(width)] + [int(k == j) for k in range(columns)]
        for j in range(columns)
    ]
    rank = 0
    for col in range(width):
        while True:
            nonzero = [i for i in range(rank, columns) if work[i][col]]
            if len(nonzero) <= 1:
                break
            nonzero.sort(key=lambda i: abs(work[i][col]))
            pivot = nonzero[0]
            for i in nonzero[1:]:
                q = work[i][col] // work[pivot][col]
                work[i] = [x - q * y for x, y in zip(work[i], work[pivot])]
        if nonzero:
            work[rank], work[nonzero[0]] = work[nonzero[0]], work[rank]
            rank += 1
    return [row[width:] for row in work[rank:]]


def saturation(vectors, columns):
    """A basis of the integer points of the rational span of integer vectors."""
    orthogonal = integer_kernel(vectors, columns)
    if not orthogonal:
        return [[int(i == j) for j in range(columns)] for i in range(columns)]
    return integer_kernel(orthogonal, columns)


def integer_span_basis(vectors):
    """A basis of the lattice spanned by integer vectors (row echelon form)."""
    work = [list(v) for v in vectors if any(v)]
    columns = len(vectors[0]) if vectors else 0
    rank = 0
    for col in range(columns):
        while True:
            nonzero = [i for i in range(rank, len(work)) if work[i][col]]
            if len(nonzero) <= 1:
                break
            nonzero.sort(key=lambda i: abs(work[i][col]))
            pivot = nonzero[0]
            for i in nonzero[1:]:
                q = work[i][col] // work[pivot][col]
                work[i] = [x - q * y for x, y in zip(work[i], work[pivot])]
        if nonzero:
            work[rank], work[nonzero[0]] = work[nonzero[0]], work[rank]
            rank += 1
    return work[:rank]


def determinant(matrix):
    """Exact determinant of a square matrix of rationals."""
    work = [[Fraction(x) for x in row] for row in matrix]
    size, result = len(work), Fraction(1)
    for col in range(size):
        pivot = next((i for i in range(col, size) if work[i][col]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            work[col], work[pivot] = work[pivot], work[col]
            result = -result
        result *= work[col][col]
        for i in range(col + 1, size):
            if work[i][col]:
                factor = work[i][col] / work[col][col]
                work[i] = [x - factor * y for x, y in zip(work[i], work[col])]
    return result


def inverse(matrix):
    size = len(matrix)
    work = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(size)]
            for i, row in enumerate(matrix)]
    for col in range(size):
        pivot = next(i for i in range(col, size) if work[i][col])
        work[col], work[pivot] = work[pivot], work[col]
        scale = work[col][col]
        work[col] = [x / scale for x in work[col]]
        for i in range(size):
            if i != col and work[i][col]:
                factor = work[i][col]
                work[i] = [x - factor * y for x, y in zip(work[i], work[col])]
    return [row[size:] for row in work]


def clear_denominators(matrix):
    """Return (d, integer matrix) with integer matrix = d * matrix."""
    common = 1
    for row in matrix:
        for x in row:
            common = common * x.denominator // gcd(common, x.denominator)
    return common, [[int(x * common) for x in row] for row in matrix]


def genus_formula(level):
    """The genus of X_0(N) from the classical formula (index, elliptic points, cusps)."""
    primes = prime_factors(level)
    index = level
    for p in primes:
        index = index // p * (p + 1)

    def count_roots(discriminant, forbidden):
        if level % forbidden == 0:
            return 0
        total = 1
        for p in primes:
            if p == 2:
                total *= 1 if discriminant == -4 else 0
            elif p == 3 and discriminant == -3:
                total *= 1
            else:
                residue = pow(discriminant % p, (p - 1) // 2, p)
                total *= 2 if residue == 1 else 0
        return total

    order_two = count_roots(-4, 4)
    order_three = count_roots(-3, 9)
    cusps = sum(euler_phi(gcd(d, level // d)) for d in range(1, level + 1) if level % d == 0)
    twelve_g = 12 + index - 3 * order_two - 4 * order_three - 6 * cusps
    if twelve_g % 12:
        raise ValueError("genus formula is not integral")
    return twelve_g // 12, cusps


def euler_phi(n):
    result = n
    for p in prime_factors(n):
        result = result // p * (p - 1)
    return result


class CuspidalSymbols:
    """H_1(X_0(N), Z) with Hecke and Atkin-Lehner operators as integer matrices."""

    def __init__(self, level):
        self.level = level
        self.points, self.index = projective_line(level)
        self._reduce_relations()
        self._integral_cuspidal_lattice()

    def _reduce_relations(self):
        level, count = self.level, len(self.points)
        sigma = [self.index[(d % level, -c % level)] for c, d in self.points]
        tau = [self.index[(d % level, (-c - d) % level)] for c, d in self.points]
        zero = {i for i in range(count) if sigma[i] == i}
        signed = {i: (min(i, sigma[i]), 1 if i < sigma[i] else -1)
                  for i in range(count) if i not in zero}
        variables = sorted({r for r, _ in signed.values()})
        column = {r: k for k, r in enumerate(variables)}
        rows, seen = [], set()
        for i in range(count):
            orbit = (i, tau[i], tau[tau[i]])
            if min(orbit) in seen:
                continue
            seen.add(min(orbit))
            row = [Fraction(0)] * len(variables)
            for k in orbit:
                if k not in zero:
                    r, s = signed[k]
                    row[column[r]] += s
            if any(row):
                rows.append(row)
        pivots, rank = [], 0
        for col in range(len(variables)):
            pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
            if pivot is None:
                continue
            rows[rank], rows[pivot] = rows[pivot], rows[rank]
            scale = rows[rank][col]
            rows[rank] = [x / scale for x in rows[rank]]
            for i in range(len(rows)):
                if i != rank and rows[i][col]:
                    factor = rows[i][col]
                    rows[i] = [x - factor * y for x, y in zip(rows[i], rows[rank])]
            pivots.append(col)
            rank += 1
        free_columns = [c for c in range(len(variables)) if c not in pivots]
        position = {c: k for k, c in enumerate(free_columns)}
        pivot_row = {col: row for row, col in enumerate(pivots)}
        self.free = [variables[c] for c in free_columns]
        self.relative_dimension = len(self.free)
        class_vector = {}
        for c, r in enumerate(variables):
            if c in position:
                vector = [Fraction(0)] * self.relative_dimension
                vector[position[c]] = Fraction(1)
            else:
                vector = [-rows[pivot_row[c]][f] for f in free_columns]
            class_vector[r] = vector
        self.coordinates = []
        for i in range(count):
            if i in zero:
                self.coordinates.append([Fraction(0)] * self.relative_dimension)
            else:
                r, s = signed[i]
                self.coordinates.append([s * x for x in class_vector[r]])

    def symbol_of_row(self, c, d):
        return self.coordinates[self.index[(c % self.level, d % self.level)]]

    def add_path(self, counts, start, end):
        """Add the Manin symbols of the path {start, end} between cusps (u, v) = u/v."""
        level, index = self.level, self.index
        for sign, cusp in ((1, end), (-1, start)):
            for c, d in path_from_zero(*cusp):
                key = index[(c % level, d % level)]
                counts[key] = counts.get(key, 0) + sign

    def _cusp_class(self, cusp, known):
        u, v = cusp
        g = gcd(u, v)
        u, v = u // g, v // g
        if v < 0:
            u, v = -u, -v
        s = 1 if v == 0 else extended_gcd(u, v)[1] if v > 1 else 0
        if v == 0:
            u = 1
        for k, (v_other, s_other) in enumerate(known):
            if (s * v_other - s_other * v) % gcd(v * v_other, self.level) == 0:
                return k
        known.append((v, s))
        return len(known) - 1

    def _integral_cuspidal_lattice(self):
        level, dim = self.level, self.relative_dimension
        common = 1
        for vector in self.coordinates:
            for x in vector:
                common = common * x.denominator // gcd(common, x.denominator)
        scaled = [[int(x * common) for x in vector] for vector in self.coordinates]
        relative_basis = [[Fraction(x, common) for x in row] for row in integer_span_basis(scaled)]
        if len(relative_basis) != dim:
            raise ValueError("Manin symbols do not span the relative homology")
        known, boundary_of_free = [], []
        for i in self.free:
            a, b, c, d = lift_to_sl2(*self.points[i], level)
            boundary_of_free.append((self._cusp_class((a, c), known), self._cusp_class((b, d), known)))
        self.cusp_count = len(known)
        boundaries = []
        for vector in relative_basis:
            image = [Fraction(0)] * self.cusp_count
            for coefficient, (head, tail) in zip(vector, boundary_of_free):
                image[head] += coefficient
                image[tail] -= coefficient
            if any(x.denominator != 1 for x in image):
                raise ValueError("boundary of an integral symbol is not integral")
            boundaries.append([int(x) for x in image])
        constraints = [[boundaries[i][k] for i in range(dim)] for k in range(self.cusp_count)]
        combos = integer_kernel(constraints, dim)
        self.basis = [
            [sum(y * relative_basis[i][j] for i, y in enumerate(combo)) for j in range(dim)]
            for combo in combos
        ]
        self.rank = len(self.basis)
        columns, chosen = [], []
        for j in range(dim):
            trial = chosen + [j]
            minor = [[row[k] for k in trial] for row in self.basis]
            if len(rational_nullspace([list(col) for col in zip(*minor)], self.rank)) == self.rank - len(trial):
                chosen = trial
            if len(chosen) == self.rank:
                break
        self._columns = chosen
        exact_inverse = inverse([[row[k] for k in chosen] for row in self.basis])
        self._inverse_scale, self._inverse = clear_denominators(exact_inverse)
        self._basis_scale, self._basis = clear_denominators(self.basis)

    def lattice_coordinates(self, numerators, denominator):
        """Integer coordinates in the lattice basis of the vector numerators / denominator."""
        rank = self.rank
        picked = [numerators[k] for k in self._columns]
        divisor = self._inverse_scale * denominator
        result = []
        for j in range(rank):
            value = sum(picked[i] * self._inverse[i][j] for i in range(rank))
            if value % divisor:
                raise ValueError("vector is not in the integral cuspidal lattice")
            result.append(value // divisor)
        for j in range(self.relative_dimension):
            rebuilt = sum(result[i] * self._basis[i][j] for i in range(rank))
            if rebuilt * denominator != numerators[j] * self._basis_scale:
                raise ValueError("vector is not in the span of the cuspidal lattice")
        return result

    def operator(self, matrices):
        """Matrix (rows = images of lattice basis vectors) of a sum of Moebius actions."""
        dim = self.relative_dimension
        scale = 1
        for vector in self.coordinates:
            for x in vector:
                scale = scale * x.denominator // gcd(scale, x.denominator)
        scaled = [[int(x * scale) for x in vector] for vector in self.coordinates]
        images = []
        for i in self.free:
            a, b, c, d = lift_to_sl2(*self.points[i], self.level)
            counts = {}
            for m in matrices:
                self.add_path(counts, moebius(m, (b, d)), moebius(m, (a, c)))
            total = [0] * dim
            for key, count in counts.items():
                if count:
                    total = [x + count * y for x, y in zip(total, scaled[key])]
            images.append(total)
        rows = []
        for vector in self.basis:
            common = 1
            for x in vector:
                common = common * x.denominator // gcd(common, x.denominator)
            image = [0] * dim
            for coefficient, column in zip(vector, images):
                if coefficient:
                    factor = int(coefficient * common)
                    image = [x + factor * y for x, y in zip(image, column)]
            rows.append(self.lattice_coordinates(image, common * scale))
        return rows

    def hecke(self, p):
        if self.level % p == 0 or not is_prime(p):
            raise ValueError("T_p is used only for primes not dividing the level")
        return self.operator([(p, 0, 0, 1)] + [(1, j, 0, p) for j in range(p)])

    def atkin_lehner(self, q):
        level = self.level
        if level % q or gcd(q, level // q) != 1:
            raise ValueError("q must divide the level exactly")
        _, x, y = extended_gcd(q, level // q)
        return self.operator([(q * x, -y, level, q)])


def apply(matrix, vector):
    """Image of a row vector under an operator given by the images of the basis."""
    size = len(matrix)
    return [sum(vector[i] * matrix[i][j] for i in range(size)) for j in range(size)]


def multiply(first, second):
    """The operator 'first, then second'."""
    return [apply(second, row) for row in first]


def minus_scalar(matrix, scalar):
    return [[x - scalar * int(i == j) for j, x in enumerate(row)] for i, row in enumerate(matrix)]


def kernel_of_all(operators, size):
    """Integer basis of the vectors killed by every operator (row vector convention)."""
    constraints = []
    for matrix in operators:
        constraints.extend([[matrix[i][j] for i in range(size)] for j in range(size)])
    return integer_kernel(constraints, size)


def combine(coefficients, basis):
    size = len(basis[0])
    return [sum(c * row[j] for c, row in zip(coefficients, basis)) for j in range(size)]


def rational_newforms(symbols, hecke):
    """Hecke eigen-systems with integer eigenvalues and a rank 2 eigen-lattice."""
    size = symbols.rank
    spaces = [((), [[int(i == j) for j in range(size)] for i in range(size)])]
    for p in sorted(hecke):
        bound = isqrt(4 * p)
        refined = []
        for system, basis in spaces:
            for a in range(-bound, bound + 1):
                shifted = minus_scalar(hecke[p], a)
                images = [apply(shifted, row) for row in basis]
                constraints = [[images[i][j] for i in range(len(basis))] for j in range(size)]
                kernel = integer_kernel(constraints, len(basis))
                if kernel:
                    refined.append((system + ((p, a),), [combine(y, basis) for y in kernel]))
        spaces = refined
    return [(dict(system), basis) for system, basis in spaces if len(basis) == 2]
