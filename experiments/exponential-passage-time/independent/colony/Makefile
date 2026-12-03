CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra
OMPFLAGS ?= -fopenmp
# Optional, for example ARCHFLAGS=-march=native when building on the run node.
ARCHFLAGS ?=

colony_verifier: src/colony_verifier.cpp
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $(ARCHFLAGS) -o $@ $<

test: colony_verifier
	python3 tests/run_selftests.py --bin ./colony_verifier

clean:
	rm -f colony_verifier

.PHONY: test clean
