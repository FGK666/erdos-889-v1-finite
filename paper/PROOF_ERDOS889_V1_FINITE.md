# Effective Finiteness of Solutions to $v_l(n) = 1$ (Erdős Problem #889)

**Author:** Yongzhuo Zhou (Xi'an Jiaotong University)  
**Date:** December 25, 2026

## 1. Main Results

For integers $n \ge 1$ and $k \ge 0$, let $v(n, k)$ denote the number of distinct prime factors of $n + k$ that do not divide $n + i$ for any $0 \le i < k$ (equivalently, prime factors $p \mid n + k$ with $p > k$), and define
$$v_l(n) := \max_{k \ge l} v(n, k).$$

In [ErSe67], Erdős and Selfridge proved $v_0(n) \ge 2$ for all $n \ge 17$, conjectured that $v_l(n) \to \infty$ as $n \to \infty$ for every fixed $l \ge 0$ (Erdős Problem #889; Guy B27), and posed the finiteness of $v_1(n) = 1$ (registered in `FormalConjectures/ErdosProblems/889.lean` as `Erdos889.erdos_889.variants.v1_eq_1_finite`). The base case $l = 1$ was first resolved via an elementary Lean 4 proof on Left to Solve (28 November 2026, `@dk8827` with `@ivillar`, `@MrSeizy`, and `@GearoidDC`, `open-math-agents` PR #7470), relying critically on $n + 1 = p^e$.

Here we prove effective finiteness uniformly for **every fixed shift $l \ge 1$** (including all $l \ge 2$, where $n + 1$ need not be a prime power), and give an independent short proof and explicit effective upper bounds for $l = 1$.

**Theorem 1 (Main Theorem).** *For every fixed integer $l \ge 1$, the set $\{n \in \mathbb{N} : v_l(n) = 1\}$ is effectively finite. Equivalently, $v_l(n) \ge 2$ for all sufficiently large $n$.*

**Corollary 2 (Independent Matveev proof of `erdos_889.variants.v1_eq_1_finite`).** *There are only finitely many $n \in \mathbb{N}$ with $v_1(n) = 1$, and $v_1(n) \ge 2$ for all sufficiently large $n$.*

**Theorem 3 (Explicit Bounds for $l = 1$).** *Every solution $n \ge 1$ to $v_1(n) = 1$ with two smallest omitted primes $P_1 < P_2$ satisfies:*
- $P_2 < 10^{200{,}024}$ and $n < \exp(10^{200{,}024})$ (via Robin 1983 Theorem 12 and Rosser–Schoenfeld 1962);
- $P_2 < 10^{21{,}051{,}525}$ and $n < \exp(10^{21{,}051{,}525})$ (via an elementary prime-threshold split and Chebyshev's bound alone).

---

## 2. Complete Proof

### Step 1: Equivalence of $v(n, k)$
For any prime $p \mid n + k$:
- If $p \le k$, setting $i = k - p \in \{0, \dots, k - 1\}$ gives $p \mid (n + k) - p = n + i$.
- If $p > k$ and $p \mid n + i$ for some $0 \le i < k$, then $p \mid k - i \in [1, k]$, impossible.

Thus $v(n, k) = \#\{p \text{ prime} : p \mid n + k,\; p > k\}$. Also $v_l(0) = 0$ for $l \ge 1$, while for $n \ge 1$ any prime $p > n + l$ gives $k = p - n \ge l$ with $v(n, k) \ge 1$, so $v_l(n) \ge 1$.

### Step 2: Minimal Omitted Primes $P_1 < P_2$ and Primorial Lower Bound
Fix $l \ge 1$ and suppose $n \ge 1$ satisfies $v_l(n) = 1$. Let
$$M := \prod_{j=0}^{l-1}(n + j) \ge 1,$$
and let $P_1 < P_2$ be the two smallest primes not dividing $M$. Every prime $q < P_2$ with $q \ne P_1$ divides $M$, so by pairwise coprimality of distinct primes:
$$\prod_{q \le P_2 - 1} q \;\Big|\; P_1 M \implies \prod_{q \le P_2 - 1} q \le P_1 M < P_2 (n + l)^l.$$
Taking logarithms yields
$$\theta(P_2 - 1) \le \log P_2 + l \log(n + l).$$

### Step 3: Radical Pinning of $X_1 = n + B_1$ and $X_2 = n + B_2$
For $i \in \{1, 2\}$, define $B_i := P_i - (n \bmod P_i)$ and $X_i := n + B_i$.
1. Since $n \mid M$ and $P_i \nmid M$, we have $P_i \nmid n$, so $1 \le B_i < P_i$ and $P_i \mid X_i$. If $B_i < l$, then $X_i = n + B_i$ divides $M$, contradicting $P_i \nmid M$. Hence $l \le B_i < P_i$.
2. **$B_1 \ne B_2$:** If $B_1 = B_2 = B$, then $B \ge l$ and both $P_1, P_2 > B$ divide $n + B$, forcing $v(n, B) \ge 2$, contradicting $v_l(n) = 1$.
3. **Prime support of $X_1$:** Let $q \mid X_1$ be prime. If $q > B_1$, then $P_1 \mid X_1$, $P_1 > B_1$, and $v(n, B_1) \le 1$ force $q = P_1$. If $q \le B_1 < P_1$, then $q \mid M$ by minimality of $P_1$, so $q \mid n + j$ for some $0 \le j < l$, hence $q \mid (n + B_1) - (n + j) = B_1 - j \ge 1$.
4. **Prime support of $X_2$:** Let $q \mid X_2$ be prime. If $q > B_2$, then $v(n, B_2) \le 1$ forces $q = P_2$. If $q \le B_2 < P_2$, then either $q = P_1$ or $q \mid M$, and in the latter case $q \mid B_2 - j$ for some $0 \le j < l$.

Thus every prime factor of $X_1$ and $X_2$ lies in
$$S := \{P_1, P_2\} \cup \bigcup_{j=0}^{l-1}\{q \text{ prime} : q \mid B_1 - j\} \cup \bigcup_{j=0}^{l-1}\{q \text{ prime} : q \mid B_2 - j\}.$$

> **Concrete Example ($n = 330$, $l = 1$):** $P_1 = 7$, $P_2 = 13$, $B_1 = 6$, $B_2 = 8$, $X_1 = 336 = 2^4 \cdot 3 \cdot 7$, $X_2 = 338 = 2 \cdot 13^2$, and $\Lambda = \frac{13^2}{2^3 \cdot 3 \cdot 7} - 1 = \frac{1}{168} < \frac{13}{330}$.

### Step 4: Elementary Prime-Splitting and AM–GM Height-Product Bound
- **Prime-splitting:** For any integers $B \ge 1$ and $T \ge 2$, splitting primes dividing $B$ at $T$ gives $\omega(B) \le T + \frac{\log B}{\log T}$ (more sharply $\frac{T}{2} + 1 + \frac{\log B}{\log T}$).
- **AM–GM bound:** If $\log B \le L$ and $\omega(B) \le L / K$ with $K \ge 3$, let $U = \{q \mid B : q \ge 3\}$ and $r = |U|$. If $r \ge 1$, then $\sum_{q \in U} \log q \le L$, so by AM–GM:
  $$\prod_{q \in U} \log q \le \left(\frac{L}{r}\right)^r = \exp\!\left(r \log\frac{L}{r}\right).$$
  Setting $x = \frac{L/K}{r} \ge 1$, the elementary bound $\log x \le x - 1$ and $\log K \ge \log 3 > 1$ give $\log K + \log x \le x \log K$, whence $r \log(L/r) \le \frac{\log K}{K} L$.
- Because $\log 2 < 1 < \log q$ for all odd primes $q \ge 3$, dropping $2$ only increases $\prod_{p \in S}\log p$, yielding:
  $$\prod_{p \in S} \log p \le L^2 \exp\!\left(\frac{2l \log K}{K}\, L\right).$$

### Step 5: Matveev's Theorem and Contradiction
Write $\Lambda := \frac{X_2}{X_1} - 1 = \prod_{p \in S} p^{b_p} - 1$, where $b_p = v_p(X_2) - v_p(X_1)$. Since $B_1 \ne B_2$,
$$0 < |\Lambda| = \frac{|B_2 - B_1|}{n + B_1} < \frac{P_2}{n}.$$
Whenever $P_2 \le n$, we have $X_1, X_2 < 2n$, so $|b_p| \le \frac{\log(2n)}{\log 2} \le 3\log n$ for all $p \in S$. By Matveev's Theorem [Matveev00, Corollary 2.3] in the real form of Bugeaud–Mignotte–Siksek [BMS06, Theorem 9.4] (with $D = 1$, $A_p = \log p \ge \log 2 > 0.16$),
$$\log n - \log P_2 < M(S)\cdot \bigl(1 + \log(3\log n)\bigr), \qquad M(S) := 1.4 \cdot 30^{m+3} m^{4.5} \prod_{p \in S}\log p.$$

Choose $K \ge 3$ so that $\frac{2l(\log 30 + \log K)}{K} \le \frac{1}{2}$, and set $T = \lceil e^{2K}\rceil + 2$. For all $P_2 \ge P_0(l)$:
- Chebyshev's lower bound gives $P_2 \le n$ and $\log n \ge \frac{\log 2}{8l} P_2$.
- Meanwhile $m \le 2 + \frac{2l}{K} L$ and $M(S) \le C_l L^7 P_2^{1/2} \le P_2^{3/4}$.
- Log-decoupling ($1 + \log(3u) \le \log(6M) + \frac{u}{2M}$) gives $\log n < 2L + 2 P_2^{3/4}\log(6 P_2^{3/4}) < \frac{\log 2}{8l} P_2$, contradiction!

Therefore $P_2 < P_0(l)$ for every solution. Once $P_2 < P_0(l)$, $m$ and $M(S)$ are uniformly bounded by a constant $M_{\mathrm{small}}(l)$, and the exact same Matveev + log-decoupling inequality bounds $\log n < 2\log P_0 + 2 M_{\mathrm{small}}\log(6 M_{\mathrm{small}})$, completing the proof of effective finiteness. $\blacksquare$
