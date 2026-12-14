"""matrix_file.py: reads the last matrix in a text file.

A matrix is a line "N R" followed by N lines of R numbers each. Other lines may stand before,
between and after matrices; the walks print progress lines and then a matrix.
"""


def _is_number(token):
    try:
        float(token)
    except ValueError:
        return False
    return True


def last_matrix(path):
    """Returns (n, r, rows) for the last matrix in the file; rows hold the numbers as strings."""
    lines = [line.split() for line in open(path)]
    found = None
    i = 0
    while i < len(lines):
        head = lines[i]
        if len(head) == 2 and all(t.isdigit() for t in head) and int(head[0]) > 0:
            n, r = int(head[0]), int(head[1])
            rows = lines[i + 1:i + 1 + n]
            if len(rows) == n and all(len(row) == r and all(_is_number(t) for t in row) for row in rows):
                found = (n, r, rows)
                i += n + 1
                continue
        i += 1
    if found is None:
        raise ValueError("no matrix in %s" % path)
    return found
