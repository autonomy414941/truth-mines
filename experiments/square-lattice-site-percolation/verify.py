"""Check the two block transports using only standard-library integer arithmetic."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from gzip import open as gzip_open
from itertools import product
import json
from math import lcm, prod
from pathlib import Path


VERTICES = [(x, y) for y in range(4) for x in range(4)]
INDEX = {v: i for i, v in enumerate(VERTICES)}
FACTORS = [
    [(x, y) for y in range(1, 4) for x in range(1, 4)],
    [(x, 0) for x in range(1, 4)],
    [(0, y) for y in range(1, 4)],
    [(0, 0)],
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def geometry(graph, offset):
    adjacency = [0] * len(VERTICES)
    ports = []
    for i, (x, y) in enumerate(VERTICES):
        for dx, dy in product((-1, 0, 1), repeat=2):
            if dx == dy == 0:
                continue
            u, v = x + dx, y + dy
            if dx and dy:
                lower_x = (min(x, u) + offset) % 2
                lower_y = (min(y, v) + offset) % 2
                keep = graph == 'J' and lower_x == lower_y
                keep |= graph == 'H' and lower_x == lower_y == 1
                if not keep:
                    continue
            if (u, v) in INDEX:
                adjacency[i] |= 1 << INDEX[u, v]
            else:
                ports.append((x, y, u, v))
    return adjacency, sorted(ports)


def bit_indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def transpose_core(mask):
    return sum(1 << (3 * (i % 3) + i // 3) for i in bit_indices(mask))


def tile_weights(graph, offset, probability, factors):
    if graph != 'H':
        a, b = probability.as_integer_ratio()
        by_size = [a**k * (b-a)**(16-k) for k in range(17)]
        return (by_size[m.bit_count()] for m in range(1 << 16)), b**16
    components = []
    denominators = []
    for sites, law in zip(FACTORS, factors):
        require(len(law) == 1 << len(sites) and min(law) >= 0 and sum(law) == 1,
                'invalid factor law')
        den = lcm(*(weight.denominator for weight in law))
        denominators.append(den)
        bits = [1 << INDEX[(x-offset) % 4, (y-offset) % 4] for x, y in sites]
        cells = {sum(bits[i] for i in bit_indices(mask)): int(weight * den)
                 for mask, weight in enumerate(law)}
        components.append((sum(bits), cells))
    return (prod(cells[mask & bits] for bits, cells in components)
            for mask in range(1 << 16)), prod(denominators)


def partition_law(graph, offset, probability, factors):
    adjacency, ports = geometry(graph, offset)
    weights, denominator = tile_weights(graph, offset, probability, factors)
    at_vertex = [0] * 16
    for j, (x, y, _, _) in enumerate(ports):
        at_vertex[INDEX[x, y]] |= 1 << j
    transposition = [ports.index((y, x, v, u)) for x, y, u, v in ports]
    all_ports = (1 << len(ports)) - 1

    @cache
    def transpose_block(block):
        return sum(1 << transposition[j] for j in bit_indices(block))

    @cache
    def transpose(partition):
        return tuple(sorted(transpose_block(block) for block in partition))

    raw = Counter()
    for mask, weight in enumerate(weights):
        remaining = mask
        blocks = []
        while remaining:
            layer = remaining & -remaining
            component_ports = 0
            remaining ^= layer
            while layer:
                neighbors = 0
                for i in bit_indices(layer):
                    neighbors |= adjacency[i]
                    component_ports |= at_vertex[i]
                layer = neighbors & remaining
                remaining ^= layer
            if component_ports:
                blocks.append(component_ports)
        closed = all_ports ^ sum(blocks)
        blocks.extend(1 << j for j in bit_indices(closed))
        raw[tuple(sorted(blocks))] += weight

    def orbit(partition):
        return tuple(sorted({partition, transpose(partition)}))

    result = {}
    for partition, weight in raw.items():
        images = orbit(partition)
        require(all(image in raw and raw[image] == weight for image in images),
                'asymmetric partition law')
        result[images[0]] = (images, len(images) * weight)
    require(sum(weight for _, weight in result.values()) == denominator,
            'invalid total mass')
    return ports, result, denominator


def read_states(states, law):
    image_keys = {image: key for key, (orbit, _) in law.items() for image in orbit}
    images = []
    masses = []
    seen = set()
    for raw in states:
        image = tuple(sorted(raw))
        require(image in image_keys, 'unknown partition representative')
        partition = image_keys[image]
        orbit, weight = law[partition]
        require(partition not in seen, 'repeated orbit')
        seen.add(partition)
        images.append(orbit)
        masses.append(weight)
    require(seen == set(law), 'missing orbit')
    return images, masses


def comparable(source, target):
    return all(any(block & other == block for other in target) for block in source)


def check_transport(offset, source, target, given, sizes):
    source_ports, source_law, source_den = source
    target_ports, target_law, target_den = target
    require(source_ports == target_ports and len(source_ports) == sizes[offset],
            'mismatched ports')
    rows, row_mass = read_states(given['rows'], source_law)
    columns, column_mass = read_states(given['columns'], target_law)
    total = int(given['total'])
    require(total > 0, 'invalid transport total')
    sent, received = [0] * len(rows), [0] * len(columns)
    for i, j, text in given['flow']:
        require(0 <= i < len(rows) and 0 <= j < len(columns), 'invalid flow indices')
        amount = int(text)
        require(amount > 0, 'invalid flow amount')
        require(any(comparable(rows[i][0], image) for image in columns[j]),
                'flow between incomparable partitions')
        sent[i] += amount
        received[j] += amount
    require(all(x * source_den == mass * total for x, mass in zip(sent, row_mass)),
            'incorrect source marginal')
    require(all(x * target_den == mass * total for x, mass in zip(received, column_mass)),
            'incorrect target marginal')
    print(f'{len(source_ports)} ports, {len(rows)} rows, {len(columns)} columns, '
          f'{len(given["flow"])} positive flows')


def verify(path):
    with gzip_open(path, 'rt', encoding='ascii') as source:
        certificate = json.load(source)
    p, u = [Fraction(certificate[key]) for key in ('p', 'u')]
    require(Fraction(1, 2) < p < 1 and 0 < u < 1, 'invalid endpoints')
    parameters = list(map(Fraction, certificate['h']))
    require(len(parameters) == 298, 'invalid number of factor probabilities')
    orbits = sorted({min(mask, transpose_core(mask)) for mask in range(512)})
    orbit_masses = dict(zip(orbits, parameters[:288]))
    core = [orbit_masses[min(mask, transpose_core(mask))]
            / (1 if mask == transpose_core(mask) else 2) for mask in range(512)]
    factors = [core, parameters[288:296], parameters[288:296], parameters[296:]]
    transports = certificate['transport']
    require(len(transports) == 2, 'expected both transports')
    for offset, pair in enumerate((('J', 'H'), ('H', 'S'))):
        source, target = [partition_law(graph, offset, p if graph == 'J' else u, factors)
                          for graph in pair]
        check_transport(offset, source, target, transports[offset], (28, 16))
    print(f'Certified p_c <= {u}')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, nargs='?',
                        default=Path(__file__).with_name('certificate.json.gz'))
    verify(parser.parse_args().certificate)
