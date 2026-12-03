"""Join the outputs of find_certificates.py into one certificate file.

usage: python3 pack_certificates.py buckling.json plate.json certificates.json.gz
"""
import gzip
import json
import sys
from fractions import Fraction as Fr


def main(buckling, plate, out):
    data = {}
    for kind, path in (('buckling', buckling), ('plate', plate)):
        with open(path) as f:
            data[kind] = json.load(f)
        data[kind]['cells'].sort(key=lambda c: (c['lo'] is not None, Fr(c['lo'] or 0)))
    text = json.dumps(data, separators=(',', ':')).encode()
    if out.endswith('.gz'):
        with open(out, 'wb') as raw, gzip.GzipFile(fileobj=raw, mode='wb', mtime=0, filename='') as f:
            f.write(text)
    else:
        with open(out, 'wb') as f:
            f.write(text)


if __name__ == '__main__':
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    main(*sys.argv[1:])
