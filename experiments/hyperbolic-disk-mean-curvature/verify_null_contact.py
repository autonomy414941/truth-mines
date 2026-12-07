"""Rational certificates for contact with the null quadric and metric jet loss."""
from fractions import Fraction as Q


def require(condition, case):
    if not condition:
        raise ValueError(case)


def gram_residual(matrix, metric):
    return [[3 * sum(Q(matrix[i][k] * matrix[j][k], weight)
                     for k, weight in enumerate(metric))
             - (metric[i] if i == j else 0)
             for j in range(4)] for i in range(4)]


def multiply(left, right):
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coefficients[i + j] += a * b
    return coefficients


def quadrics(matrix, height, metric, max_degree):
    components = [[1], [0, 1], [0, 0, 1], height]
    null = [0] * (max_degree + 1)
    squared_norm = {}
    for i, left in enumerate(components):
        for j, right in enumerate(components):
            for degree, value in enumerate(multiply(left, right)[:max_degree + 1]):
                null[degree] += matrix[i][j] * value
        for p, a in enumerate(left):
            for q, b in enumerate(left):
                if p + q <= max_degree:
                    squared_norm[p, q] = squared_norm.get((p, q), 0) + metric[i] * a * b
    return null, squared_norm


def check_null_curve():
    metric = [2 * (j + 1) * Q(3, 2) ** j for j in range(4)]
    matrix = [[0, 0, 1, 4],
              [0, -2, -4, 2],
              [1, -4, 4, -2],
              [4, 2, -2, 1]]
    require(gram_residual(matrix, metric) == [[0] * 4 for _ in range(4)],
            "unitary real structure")
    # Retaining the other entries while forcing the degree-four null identity fails.
    wrong = [row.copy() for row in matrix]
    wrong[2][2] = -2 * wrong[1][3]
    require(gram_residual(wrong, metric)[1][2] != 0, "forced fourth-order cancellation")

    # If the first row has only one nonzero entry, its modulus is fixed by its norm.
    only_second = metric[0] * metric[2] / 3
    only_third = metric[0] * metric[3] / 3
    require(3 * 4 * only_second / metric[1] > metric[1],
            "row one is too long in the first exceptional case")
    require(3 * only_third / metric[2] < metric[1],
            "row one is too short in the other exceptional case")

    height = [0, 0, 0, 1]
    null, _ = quadrics(matrix, height, metric, 4)
    require(null == [0, 0, 0, 0, 8], "unadjusted cubic misses the null quadric")
    for degree in range(4, 13):
        defect, _ = quadrics(matrix, height, metric, degree)
        height.append(-Q(defect[degree], 2 * matrix[0][3]))
    null, squared_norm = quadrics(matrix, height, metric, 12)
    require(null == [0] * 13, "implicit null curve")
    for p in range(7):
        for q in range(7 - p):
            target = metric[p] if p == q else 0
            require(squared_norm.get((p, q), 0) == target, ("six-jet", p, q))
    require(squared_norm[3, 4] == squared_norm[4, 3] == -metric[3],
            "first nonradial metric terms at degree seven")


def difference(left, right):
    length = max(len(left), len(right))
    return [(left[j] if j < len(left) else 0) - (right[j] if j < len(right) else 0)
            for j in range(length)]


def derivative(poly):
    return [j * coefficient for j, coefficient in enumerate(poly) if j]


def graph_data(height):
    # At x=0 on the Monge graph (x,y,x^2/2+height(y)).
    slope = derivative(height)
    determinant = multiply(slope, slope)
    determinant[0] += 1
    # K det(g) is height''/(1+slope^2) on that line.
    return determinant, derivative(slope)


def check_metric_jet_loss():
    saddle = [0, 0, Q(-1, 2)]
    perturbed = saddle + [0] * 4 + [1]
    old_metric, old_numerator = graph_data(saddle)
    new_metric, new_numerator = graph_data(perturbed)
    metric_change = difference(new_metric, old_metric)
    curvature_change = difference(multiply(new_numerator, old_metric),
                                  multiply(old_numerator, new_metric))
    require(metric_change[:8] == [0] * 7 + [-14], "agreement of metric six-jets")
    require(curvature_change[:6] == [0] * 5 + [42],
            "metric six-jets give curvature four-jets; order five can differ")


if __name__ == "__main__":
    check_null_curve()
    check_metric_jet_loss()
    print("PASS: null Gram identity, exceptional rows, implicit null Taylor series "
          "through degree 12, sixth-order metric contact and curvature jet loss")
