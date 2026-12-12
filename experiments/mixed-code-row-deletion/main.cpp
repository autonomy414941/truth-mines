#include "completion.hpp"

int main(int argc, char** argv) {
    try {
        mixed::require(argc == 2, "expected number of binary coordinates");
        const std::string bits(argv[1]);
        if (bits == "6") mixed::verify(5,6,7,10,8,std::cin);
        else if (bits == "8") mixed::verify(7,6,8,11,10,std::cin);
        else if (bits == "10") mixed::verify(9,3,7,9,8,std::cin);
        else if (bits == "12") mixed::verify(11,2,7,11,10,std::cin);
        else if (bits == "13") mixed::verify(12,1,7,9,8,std::cin);
        else throw std::runtime_error("unknown case");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
