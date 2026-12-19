# The first four denominators are also the first five

Saar Shai · Independent researcher · Computational note v1.0.0 · 13 December 2026 · AI-assisted

This AI-assisted note has not undergone external peer review. See [scope and attribution](DISCLOSURE.md).

**First start: 1,255,062,759,604,928,928,164,664.**

For a denominator $n$, put the fractions $1/n,2/n,\ldots,n/n$ on a circle.
Exactly $\varphi(n)$ of them are already in lowest terms.
Call the denominator good if **at most half** are in lowest terms.
The endpoints $0/n$ or $n/n$ represent the same point. Use only one.

The first four consecutive good denominators start at the number above.
The first five start there too. The prefix before it contains no good block of four.
This is a statement about the first occurrence, separate from the limiting rarity result.

[Read the paper](https://github.com/SaarShai/totient-runs/blob/v1.1.1/paper/first-four.pdf) · [Latest paper release](https://github.com/SaarShai/totient-runs/releases/tag/v1.1.1)

## What happens there

Use the even center $M=1255062759604928928164666$.
The table uses the last few digits of each denominator.

| Offset from $M$ | Ending | In lowest terms | Result |
|---:|---:|---:|---|
| −3 | 663 | Almost 100% | Fails |
| −2 | 664 | 33.31623% | Passes |
| −1 | 665 | 49.98160% | Passes |
| 0 | 666 | 49.66186% | Passes |
| +1 | 667 | 49.99502% | Passes |
| +2 | 668 | 49.59799% | Passes |
| +3 | 669 | 99.95499% | Fails |

Every even denominator passes because at least half its numerators are even.
Every block of four contains two odd denominators $m-1$ and $m+1$.
They share no prime divisor because their difference is two.
An odd number cannot score exactly half.
So we need two disjoint sets of odd primes, each large enough to bring a score below half.
If that happens, **all five** positions from $m-2$ through $m+2$ pass.
The center $m=2$ cannot work because the first score is one.

For this particular pair,
$$
 \begin{aligned}
 M-1&=5\cdot7\cdot11\cdot19^2\cdot23\cdot31\cdot37\cdot41\cdot71\cdot83\cdot113\cdot439\cdot28559,\\
 M+1&=3\cdot13\cdot17\cdot29\cdot43\cdot47\cdot53\cdot59\cdot61\cdot103\cdot277\cdot1427\cdot4159 .
 \end{aligned}
$$
Their exact counts of reduced numerators are respectively $627300437223767408640000$ and $627468935376243303383040$.
See [factorizations and margins](check.txt). The two outside checks establish the exact length of this particular run.

## Why an exhaustive proof is possible

1. Each prime $p$ present lowers the score by the factor $(p-1)/p$. Extra copies do nothing.
2. Even using the smallest 20 odd primes cannot bring the **combined** score below $1/4$.
   The two odd neighbors therefore need at least 21 distinct primes together.
3. Consider each odd prime in order. It can divide the left neighbor, divide the right one, or divide neither.
   For each partial list, the smallest unused primes are both cheapest and most effective.
   Reject the list when even they cannot reach the required score within the remaining product budget.
   For an earlier even center, each neighbor is below $M$, so their product is below $M^2$.
4. Each chosen prime also fixes the remainder of $m$ on division by that prime.
   Combine these conditions with evenness. When the modulus reaches $M$, at most one possible center below $M$ remains.
   Test any survivor, treating an incomplete test as a possible hit.

The last convention is vital. A negative result excludes everything only if no unexamined case can have been discarded.

## Machine-checked minimum

The [Lean project](proof/Minimality.lean) states the minimum directly as an integer theorem for four and five.
Its [first module](proof/FareyMarker.lean) proves the even case, the two odd counts, the five successes and the reduction to even centers.
[Coverage](proof/Coverage.lean) establishes that a negative result from the [search](proof/MarkerSearch.lean) proves exclusion.
The [finite computation](proof/MarkerRun.lean) uses Lean's native evaluation.
The computation trusts Lean's code generation and compiler. The mathematical reduction and the successful example use the standard kernel axioms alone.
The final minimum uses the compiled calculation. No assumption about an earlier bound remains.

With Lean 4.28.0 and its matching mathlib, build in the **proof** directory.

~~~sh
lake exe cache get
lake build
~~~

The package precompiles only the executable search module. The second command runs the proof.

## Independent computational checks

The standalone [C++ search](search.cpp) used exact integer comparisons.
[Immediately below the center](below.txt) it visited 129,007,373 nodes and tested 5,393,846 individual candidates.
It found no solution and left no unresolved case. [Including $M$](upto.txt) gave exactly one.
[Controls](controls.txt) compared complete result lists with direct counting in 156 smaller problems.
These deliberately change the threshold to produce successes and failures.

The [independent Python implementation](proof.py) uses a different split of the search.
For the optional independent C++ checks, install GMP and use the paths for your system.
The supplied build script assumes Homebrew on Apple silicon.

~~~sh
sh build.sh
./search 1255062759604928928164665 4
./search 1255062759604928928164666 4
python3 controls.py
python3 proof.py
~~~

## Credit and scope

[OEIS A119432](https://oeis.org/A119432) defines the full set. [OEIS A119434](https://oeis.org/A119434) records the related single-number condition.
The preliminary literature search found no earlier statement of this particular minimum.
That search did not establish originality, and its review of the witness alone did not establish minimality.
The latter rests on the proofs above.

The related [odd abundant pair](https://primepuzzles.net/puzzles/puzz_880.htm) concerns the **sum of divisors**.
Every abundant integer also passes the totient test, so each odd abundant pair n, n+2 gives a run of five, n−1 to n+3.
The 32-digit pairs of J. K. Andersen and Emmanuel Vantieghem on that page therefore gave larger runs of five before this work; the paper credits them.
The converse fails: plenty of denominators pass the totient test while failing the divisor test.


Run `gp -q check.gp` to check the seven local factorizations. Run `python3 proof.py` separately for the full exclusion. Compare its single center with [the replay](exhaustive.txt). The full Lean build trusts compiled evaluation in MarkerRun.lean.
