# Reproducing the coefficient checks

From this directory run the following commands with Python 3.11 or later and a C++17 compiler.

```sh
python3 -B eight.py
c++ -O3 -std=c++17 seven.cpp -o seven
./seven
```

[output.txt](output.txt) records the C++ result first, followed by the Python result. Neither calculation uses external libraries or floating-point arithmetic. Leave Python assertions enabled.

## Eight vertices

Use labels 0 through 7 in the order u, v, a₀, a₁, b₀, b₁, c₀, c₁. The two markers are 01 and 67. The selection is 23 and 45. For each consecutive cycle pair in the paper, [eight.py](eight.py) takes the repeated connector set R and the six singly occurring unmarked edges D. It enumerates the coefficients of every monomial with R repeated and any subset of D used once. These are direct forest counts in the original graph.

On the squared-norm side, each term is an inner product of unit vectors. A diagonal term contributes one. We subtract those and previously forced terms from the coefficient. When the absolute residual equals the sum of the remaining multiplicities, every remaining inner product has the sign of the residual and absolute value one. The program checks that this process forces −1 for all seven required pairs. The unit norms and independence of the dangling forest are proved in Section 2.

## Seven vertices

[seven.cpp](seven.cpp) implements Section 5. It sums the signed contributions to each coefficient once in a 64-bit integer. Each exponent is 0, 1 or 2. Nineteen ternary digits suffice because two edges are marked. The largest code is 3¹⁹−1, within signed 32-bit range. Processing six leading digits separately keeps the counter array below 13 MB. Generously bounding by 2¹⁹ possible selections and 2³⁸ ordered pairs per selection still gives fewer than 2⁵⁸ updates.
