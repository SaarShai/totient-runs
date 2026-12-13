set -eu
clang++ -O3 -std=c++20 -Wall -Wextra -I/opt/homebrew/include search.cpp -L/opt/homebrew/lib -lgmpxx -lgmp -o search
