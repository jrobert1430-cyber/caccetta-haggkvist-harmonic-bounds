# Harmonic Ball-Growth, a Logarithmic Directed Girth Bound, and Improved All-Orders Caccetta–Häggkvist Thresholds for $k \ge 6$

**Author:** Josh Roberts  
**Repository:** https://github.com/jrobert1430-cyber/caccetta-haggkvist-harmonic-bounds

## Summary of Main Results

Applying the non-uniform harmonic girth theorem of Aharoni–Berger–Chudnovsky–Guo–Zerbib (2023) inside punctured BFS out-balls $B_{m-1}^+(v)$ together with opposite-ball separation, strong induction on order, and a directed $m$-th power bootstrap $G^{(m)}$ yields three unconditional all-orders theorems:

1. **Harmonic Ball-Growth (Theorem 2.2):** Exact rational recurrence $\tilde{y}_m$ bounding $|B_m^+(v)| \ge \tilde{y}_m r$ and giving $\operatorname{ch}(7) \le 3/17 \approx 0.17647$ in five lines.
2. **Exact Harmonic & Logarithmic Girth Bounds (Theorem 3.1):**
   $$g < \frac{n-1}{r} + 2H_{\lfloor g/2 \rfloor} - c_g \quad (g \ge 4), \qquad \operatorname{dgirth}(G) < \frac{n-1}{r} + 2\ln\!\left(\frac{n-1}{r}\right) \quad (g \ge 3),$$
   improving Shen's (2002) $n/r + 73$ for every digraph with $(n-1)/r \le 7 \times 10^{15}$.
3. **Strong-Induction & Directed-Power Bootstrap (Theorem 4.1):** Exact rational certificates improving all-orders $\operatorname{ch}(k)$ for every $k \ge 6$, including purely elementary $\operatorname{ch}(7) \le 3467/20000 = 0.17335$ (zero flag algebras) and bootstrapped $\operatorname{ch}(6) \le 1867/10000 = 0.18670$ (from $c_3 \le 1453/4292$).

## Reproduction

```bash
python3 verify/verify.py
```

Requires Python 3 and `z3-solver` (`pip install z3-solver`). All five suites use exact integer, `fractions.Fraction`, and Z3 arithmetic with zero floating-point trust.

## AI-Assistance Disclosure

In preparing this research note and exact verification suite, the author used custom locally trained reasoning models and an automated verification harness developed by the author, alongside general-purpose large language model assistants (Gemini and Claude), to assist with literature cross-checking, proof structuring, and Python/Z3 verification engineering. Every mathematical claim is deterministically verified by `verify/verify.py`; no LLM or external service is required to reproduce any result.

## License

Dual-licensed: code and verification scripts under **Apache-2.0**, manuscript prose (`paper/`) under **CC-BY-4.0**. See `LICENSE`.
