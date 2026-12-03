# make             build markov_cert and cert_tests with OpenMP
# make OPENMP=0    build without OpenMP (single thread)
# make test        build and run the light test suite
# Run `make clean` before switching OPENMP; the flags are not tracked as dependencies.

CXXFLAGS ?= -O3
WARNINGS := -std=c++20 -Wall -Wextra -Wpedantic
OPENMP ?= 1
ifeq ($(OPENMP),1)
  PARALLEL := -fopenmp
else
  PARALLEL := -Wno-unknown-pragmas
endif

all: markov_cert cert_tests

markov_cert: markov_cert.cpp markov_cert.hpp
	$(CXX) $(WARNINGS) $(CXXFLAGS) $(PARALLEL) -o $@ markov_cert.cpp

cert_tests: cert_tests.cpp markov_cert.hpp
	$(CXX) $(WARNINGS) $(CXXFLAGS) $(PARALLEL) -o $@ cert_tests.cpp

test: cert_tests
	./cert_tests

clean:
	rm -f markov_cert cert_tests

.PHONY: all test clean
