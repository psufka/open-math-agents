# Fourth powers of distinct primes

**The largest positive integer that cannot be written as a sum of fourth powers of distinct primes is 340,250,525,752. Exactly 31,332,338,304 positive integers have no such representation.** This is the fourth-power conjecture attributed to T. D. Noe in [OEIS A121571](https://oeis.org/A121571). The related cubic case was established by [Fuller and Nichols](https://cs.uwaterloo.ca/journals/JIS/VOL18/Fuller/fuller2.pdf).

The proof uses an exhaustive finite count, a certified consecutive interval, and an elementary extension to infinity. Lean has verified both assertions locally in the exact original statement, `NoeCertificate.complete`, with the three standard project axioms. The archive contains every local Lean source needed to replay the proof against the project’s pinned dependencies. [Full Lean proof in the download](A121571-proof.zip)

Two independently written programs reproduce all 240 residue counts. They agree with the formal proof on all 31,332,338,304 positive exceptions. The supplied certificate and computer programs also check every integer above the boundary through a finite interval argument and its extension to infinity. [Residue counts](residues.tsv) · [187-class proof in the download](A121571-proof.zip)

The upstream project had already merged a proof excluding the boundary integer. The original single-file upper-bound submission reached its 30-minute time limit. A revised version was uploaded on the same pull request. GitHub’s Lean checker accepted the theorem that the four finite subtotals imply the total count. [Upper-bound submission](https://github.com/lefttosolve2/open-math-agents/pull/118096) · [First GitHub verdict](https://github.com/lefttosolve2/open-math-agents/actions/runs/46308084854/job/141487952085) · [Count submission](https://github.com/lefttosolve2/open-math-agents/pull/122958) · [GitHub verification](https://github.com/lefttosolve2/open-math-agents/actions/runs/46319032957/job/141522600554)

## 1. Count up to the proposed last exception

Write $B=340250525752$. A prime $p\ge 7$ is coprime to 240, and $p^4\equiv1\pmod {240}$. This follows modulo 16, 3 and 5 separately. Put $w(p)=(p^4-1)/240$. A sum of $k$ distinct such prime powers has the form $240q+k$, where $q$ is a sum of their $k$ distinct weights. The possible contributions from the primes 2, 3 and 5 are $0,16,81,97,625,641,706,722$.

There are 132 eligible primes from 7 through 761 with $p^4\le B$. Taking the lightest primes first shows that at most 75 of them can occur in a sum at most $B$. For the first $i$ primes let $D_{i,k}$ be the set of quotient sums formed using exactly $k$ of them. Start with $D_{0,0}=\{0\}$ and all other rows empty. For the next prime $p$ the exact recurrence is

$$D_{i+1,k}=D_{i,k}\;\cup\;\{x+w(p):x\in D_{i,k-1}\}.$$

These two choices omit or use $p$. All weights are positive, so discarding quotients above $\lfloor B/240\rfloor$ preserves the answer throughout the desired range. For each residue $r$ modulo 240, combine the rows for all $k$ and all small-prime contributions $s$ satisfying $k+s\equiv r\pmod {240}$. In that residue's quotient coordinates the row shifts by $\lfloor(k+s)/240\rfloor$. Taking the union counts numbers with several representations just once.

The 240 rows contain **31,332,338,304** missing integers and **308,918,187,449** represented integers including zero. Their total is $B+1$. The greatest missing value is $B$ itself. The project already had a separate formal proof excluding the boundary integer. [Merged Lean source](https://github.com/lefttosolve2/open-math-agents/blob/28779de46400516629895130254f32afc1f5a011/proofs/oeis-a121571.R1.H1.lean)

The per-residue counts and greatest missing values are in [residues.tsv](residues.tsv). Two independently written programs reproduced every entry of the table. The C++ calculation advances through adjacent cardinality rows. The Python calculation advances through primes and stores the integer bitmaps in compressed blocks. [C++ counter](count_exceptions.cpp) · [Independent Python counter](count_independently.py)

## 2. Certify the interval above the boundary

A certificate entry $(n,k,a,b)$ asserts that all integer quotients in $[a,b]$ can be formed with exactly $k$ of the first $n$ eligible primes starting at 7. The 118 starting entries are checked directly by the recurrence in section 1. Three rules extend them.

1. Adding a fresh prime $p$ increases $k$ by one and translates the interval by $w(p)$.
2. Taking the complement inside a prefix of $n$ primes with total weight $S$ replaces $k$ by $n-k$ and $[a,b]$ by $[S-b,S-a]$.
3. Overlapping or adjacent intervals for the same $k$ give their union. All witnesses remain available in the largest prefix used by the intervals.

The supplied certificate applies these rules using at most the first 140 primes from 7 through 823. It contains 12,504 entries. The final residue checks add one of the eight possible small-prime contributions. They give a common consecutive interval $[467910329514,935669206554]$ and extend down to $B+1$ except for eight residue classes. [Interval certificate](intervals.json)

The eight outstanding ranges reduce in pairs to four quotient checks. In each pair the integer is $240q+k+s$, with $s$ equal to 81 or 706. A representation of $q$ with $k$ primes can use the contribution $s$. A representation with $k+65$ primes can use $s-65$, which is respectively 16 or 641.

| $k$ | Inclusive quotient range | Verified cardinalities |
| --- | --- | --- |
| 5 | 1,417,710,522 to 1,528,486,176 | 70 covers every quotient |
| 6 | 1,417,710,522 to 1,659,379,393 | 71 covers all but 29, and 6 covers those 29 |
| 7 | 1,417,710,521 to 1,803,159,181 | 7 covers every quotient |
| 8 | 1,417,710,521 to 1,949,626,369 | 8 covers every quotient |

The upper-cardinality calculation starts with the lightest $K$ primes, for $K=70$ or $71$. Every other $K$-set removes and adds equal numbers of primes. If $v$ is the largest weight in the starting set, omitting $u$ costs $v-u$ and adding $w$ costs $w-v$. These costs are nonnegative. Grouping the two lists of costs by the number of exchanged primes gives an exact calculation with a small number of rows. For the low-cardinality calculation, the sum of the first $j$ entries in any increasing list of $k$ weights of sum at most $Q$ is at most $jQ/k$. This justifies truncating intermediate rows. Two implementations checked the windows, and the 29 six-prime witnesses can also be checked individually. [GMP audit](verify_windows.cpp) · [Packed-word audit](verify_windows_packed.cpp) · [Witnesses](six_prime_witnesses.json)

## 3. Extend the interval to infinity

Suppose every integer of $[A,U]$ is represented using primes from a set $P$. A fresh prime $p$ gives $[A+p^4,U+p^4]$. If $p^4\le U-A+1$, these intervals touch or overlap, and every integer of $[A,U+p^4]$ is represented using $P\cup\{p\}$.

Use $A=467910329514$, $U=935669206554$ and the primes through 823. The initial width $U-A+1$ is exactly $827^4$. For primes $823<p\le2^{65}$, a list of 225 increasing primes verifies that each next fourth power fits the current width. The final width is at least $(2^{65})^4$. The listed primes suffice for the size inequality even for primes skipped between them, since a skipped prime is smaller than the next listed one. Each listed prime comes with a Lucas certificate. The verifier completely factors its predecessor and proves the given element has multiplicative order $p-1$ modulo $p$. [Tail certificate](tail.json) · [Verifier](verify_intervals.py)

For $p>2^{65}$ set $l=\lfloor\log_2(p-1)/5\rfloor$, $N=2^{5l}$ and $t=2^{4l+4}$. Then $l\ge13$, $N<p$ and $p\le 2^{5l+5}$. For every integer $j\ge0$ the elementary least-common-multiple bound $2^n\le(n+1)\operatorname{lcm}(1,\dots,n)$ gives

$$2^j\le(j+1)(\pi(2^j)+1).$$

Indeed $\operatorname{lcm}(1,\dots,2^j)\le(2^j)^{\pi(2^j)}$, since each largest prime power in that factorization is at most $2^j$. Here $\pi(x)$ counts primes at most $x$. Taking base-2 logarithms proves the stated inequality. The least-common-multiple inequality is available as `Chebyshev.two_pow_le_mul_lcmUpto` in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean).

Induction from $l=13$ gives $64(5l+1)\le2^l$. Also $2t+1\le64\cdot2^{4l}$. Hence $(5l+1)(2t+1)\le N$, so the preceding inequality gives $\pi(N)\ge2t$. At most $t$ primes are below $t$. There are therefore at least $t$ primes in $[t,N]$, all above 823 and below $p$. Their fourth powers have total at least $t^5=2^{20l+20}\ge p^4$.

Now adjoin every prime above 823 in order. For a prime through $2^{65}$ the finite chain proves that its fourth power fits. For a larger prime the earlier primes in $[t,N]$ already contribute at least its fourth power to the width. The interval keeps the same left endpoint and its right endpoint increases without bound. Section 2 supplied every missing residue between $B+1$ and this interval. Combined with section 1 this proves both assertions. The project’s Lean checker verified this extension to infinity from three finite hypotheses. [Formal proof, pull request #112906](https://github.com/lefttosolve2/open-math-agents/pull/112906)

## Reproduce the computation

From this directory run `python3 verify.py --packed`. Add `--independent-count` to repeat the independent count in Python as well. It requires Python 3.8 or newer, a C++20 compiler, zlib and the GMP C++ library. On a system with GMP in a custom prefix, set `GMP_PREFIX` to its installation directory. The script builds the verifiers, recomputes the certificates and all 240 residue counts, and compares them to the supplied results. Temporary bitmaps and binaries live in a temporary directory that is removed at completion. `python3 verify.py --part coverage --packed` and `python3 verify.py --part count` run the pieces individually.
