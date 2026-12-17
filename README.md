# C_33a: Lower Bound for the Binary Ihara Constant A(2)

## Certified Result

$$
A(2) \ge \frac{9007199254740990}{25205528006163757} = 0.357350151623023747\ldots
$$

- **Live record (`SDP2026-33a`)**: `16382 / 45843` (`0.357350086163645486...`), gain `+6.5459378261e-8`
- **Open PR #1075 (`d3lefts`)**: `3495250 / 9781023` (`0.357350146298602918...`), gain `+5.324420829e-9`

## Method and Theorem Transfer

This bound operates strictly inside the Lean-formalized elliptic-base and degree-8 restricted Lie framework of Brian Yu (`SDP2026-33a`, `spiderduckpig/binary-ihara` commit `7e4ddc8ab6fab79b7819471c993e946e16a5ea4d`):

1. **Base curve and ramification (`Three.Seed`, `Three.Criterion.layers`, `Index.Elliptic`)**: Over the elliptic curve `y^2 + y = x^3 + x` over `F_2`, all 5 rational points split completely and only one degree-7 place above `x^7 + x + 1` ramifies, with upper break cut `z = a / b` (`2 < z < 3`). For any `0 < t < 1` and price bound `R` satisfying `1 - 3*t + 7*R < 0` with `Estimate C t R`, `Three.layers` yields covers of unbounded degree `d` with at least `5*d` rational points and genus `d <= g <= 1 + 7*(1 + z)*d/2`, giving `A(2) >= 10 / (7*(1 + z))`.
2. **Degree-8 22-slot local estimate (`Eight.Data`, `Eight.AnchorBound`, `Eight.CompanionBound`, `Eight.RowBound`, `Eight.Sums`)**: Uses the exact same 22 restricted Lie elements through degree 8, the exact same anchor discount `cstar(t) = 1 - (1 - t)*t^3 / h(t)`, and the exact same companion prices `u(t, p)` for `0 <= p <= 9` (requiring `p <= 9`, `hk : 10 <= k`, `2*S < 2^(k-10)`).
3. **Joint optimization of `t` and periodic binary cut `z`**:
   - Optimizing the parameter from `t = 22/51` (`0.4313725...`) to `t = 503/1166` (`0.4313893...`) lowers the score `1 - 3*t + 7*R` enough to place an earlier occupied bit at position 24 (blocked at `t = 22/51`) and continue to a period-52 binary cut.
   - Occupied bit positions in `3 - z` (1-indexed after the binary point): `[9, 12, 13, 20, 24, 29, 32, 34, 36, 38, 41, 43, 44, 47, 50, 52]`, corresponding to periodic gaps `[3, 1, 7, 4, 5, 3, 2, 2, 2, 3, 2, 1, 3, 3, 2, 9]`, period `P = 52`, `r = 16` occupied bits per period, and weight shift `P - r = 36` per period.
   - Every gap satisfies `1 <= g <= 9`, so every companion satisfies `0 <= p <= 9` identically to `SDP2026-33a`.
   - Exact cut:
     `z = 13500348948460760 / 4503599627370495 = 2700069789692152 / 900719925474099`.
   - Exact score: `1 - 3*t + 7*R = -0.000000000000031005... < 0`.

## Files

- `witness.json`: Exact integer/rational parameters of the period-52 cut and `t = 503/1166`.
- `verify_c33a.py`: Standalone zero-float pure-stdlib Python 3 verifier.

## Verification

Run:

```bash
python3 -W error verify_c33a.py
```

The verifier performs:
- AST zero-float self-audit.
- Exact replay of `SDP2026-33a` (`16382/45843`) and PR #1075 (`3495250/9781023`).
- Exhaustive `matchesRow` and injectivity verification over the full base window `0 <= j < 62` (79 entries) and the second period `62 <= j < 114` (147 entries total), plus exact periodic-shift checks (`weight_shift`, `coin_shift`, `distance_shift`, `ones(b - num) == 36`).
- Exact rational evaluation of `1 - 3*t + 7*R < 0` and direct `Code.price` cross-check.
- 8/8 planted-error negative controls.
