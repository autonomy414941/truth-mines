import re
def parse_lex(path):
    txt = open(path, encoding='latin-1').read()
    out = []
    for m in re.finditer(r'(manifold\S*?)\s*=\s*\[(.*?)\]\s*\]', txt, re.S):
        name = m.group(1)
        body = m.group(2) + ']'
        facets = [tuple(int(x) for x in t.split(',')) for t in re.findall(r'\[([\d,\s]+)\]', body.replace('\n', ''))]
        out.append((name, facets))
    return out
def parse_types(path):
    d = {}
    for line in open(path, encoding='latin-1'):
        if ':' in line:
            a, b = line.split(':', 1)
            d[a.strip()] = b.strip()
    return d
