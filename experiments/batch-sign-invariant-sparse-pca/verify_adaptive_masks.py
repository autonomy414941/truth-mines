"""Compare complete adaptive transcript laws in a binary correlation experiment."""
from collections import defaultdict
from fractions import Fraction
from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


SIGNS = (-1, 1)


def row_probability(observation, orientation, agreement):
    # The product of two observed coordinate signs agrees with the mask parity
    # with the given probability before a reset. One hidden parity suffices.
    return agreement if observation == orientation else 1 - agreement


def resets(history, age, cap):
    return not history or age == cap or history[-1] < 0


def target_law(length, cap, agreement):
    probabilities = {}

    def extend(history, mask, age, mass):
        if len(history) == length:
            probabilities[history] = probabilities.get(history, 0) + mass
            return
        new_run = resets(history, age, cap)
        choices = SIGNS if new_run else (mask,)
        for orientation, bit in product(choices, SIGNS):
            weight = mass * row_probability(bit, orientation, agreement) / len(choices)
            extend(history + (bit,), orientation, 1 if new_run else age + 1, weight)

    extend((), 1, 0, Fraction(1))
    return probabilities


def routed_law(length, cap, size, agreement, remask):
    probabilities = defaultdict(Fraction)
    max_batches = 0

    def expose(history, local, logical_age, used, physical, extra, mass):
        nonlocal max_batches
        if len(history) == length:
            probabilities[history] += mass
            max_batches = max(max_batches, used)
            return
        fresh_run = resets(history, logical_age, cap)
        open_batch = fresh_run and size - local < cap
        physical_choices = SIGNS if open_batch else (physical,)
        extra_choices = SIGNS if fresh_run and remask else (extra,)
        for owner, added, bit in product(physical_choices, extra_choices, SIGNS):
            p = row_probability(bit * added, owner, agreement)
            weight = mass * p / (len(physical_choices) * len(extra_choices))
            expose(history + (bit,), 1 if open_batch else local + 1,
                   1 if fresh_run else logical_age + 1, used + int(open_batch),
                   owner, added, weight)

    expose((), size, 0, 0, 1, 1, Fraction(1))
    budget = (length + size - cap) // (size - cap + 1)
    require(max_batches <= budget, "physical batch bound")
    return dict(probabilities)


def check_transcripts():
    for cap, size in ((1, 3), (2, 2), (2, 3), (3, 4)):
        for agreement in (Fraction(1, 2), Fraction(3, 4)):
            target = target_law(5, cap, agreement)
            actual = routed_law(5, cap, size, agreement, True)
            require(sum(target.values()) == 1, "target must be a probability law")
            require(actual == target, "adaptive transcripts differ")
    agreement = Fraction(3, 4)
    target = target_law(5, 2, agreement)
    reused = routed_law(5, 2, 3, agreement, False)
    require(any(reused[h] != p for h, p in target.items()), "failed to detect a reused mask")


if __name__ == "__main__":
    check_transcripts()
    print("PASS: exact complete transcript laws for adaptive resets, routing budgets and mask-reuse control")
