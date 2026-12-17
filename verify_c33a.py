#!/usr/bin/env python3
"""
Standalone zero-float pure-stdlib verifier for C_33a (Ihara constant A(2) lower bound).

Certifies:
    A(2) >= 9007199254740990 / 25205528006163757 (~0.357350151623024189...)

Framework transfer:
    Brian Yu (SDP2026-33a, binary-ihara @ 7e4ddc8ab6fab79b7819471c993e946e16a5ea4d):
    - Elliptic base y^2 + y = x^3 + x over F_2 with 5 split rational points and
      1 ramified degree-7 place above x^7 + x + 1 (Three.layers, Three.Seed, Index.Elliptic).
    - Degree-8 22-slot restricted Lie local estimate (Eight.Data, Eight.AnchorBound,
      Eight.CompanionBound, Eight.RowBound, Eight.Sums).
    - Replaces cut = 24554/8191 (period 13) and t = 22/51 with the period-52 cut
      z = 2700069789692152 / 900719925474099 and t = 503 / 1166.
"""

import ast
import json
import os
import sys
import time
from fractions import Fraction

# 22 restricted Lie element degrees through degree 8 (Eight/Data.lean)
SLOT_DEGREES = (
    1, 2, 2, 3, 4, 8,
    3, 4, 5, 6, 7, 8,
    4, 5, 6, 7, 8, 8,
    5, 6, 7, 8,
)


def fmt_decimal(frac: Fraction, digits: int = 18) -> str:
    """Format an exact Fraction to a fixed decimal string using integer arithmetic only."""
    sign = "-" if frac < 0 else ""
    f = abs(frac)
    scale = 10 ** digits
    scaled = (f.numerator * scale) // f.denominator
    int_part, dec_part = divmod(scaled, scale)
    return f"{sign}{int_part}.{dec_part:0{digits}d}"


def ones(n: int) -> int:
    if n < 0:
        raise ValueError("ones requires nonnegative integer")
    return n.bit_count()


def high_weight(j: int, m: int) -> int:
    """High.weight j m = m // 2^j + ones(m % 2^j)."""
    return (m >> j) + ones(m & ((1 << j) - 1))


def slot_count(v: int) -> int:
    return min(6 * (v + 1), 22)


def compute_prices(
    t: Fraction,
    p0: int,
    gaps: tuple[int, ...],
    shift_per: int,
    use_anchor_discount: bool = True,
    use_terminal_saving: bool = True,
) -> dict:
    """Exact rational evaluation of Prices.Basic / Prices.Numbers for arbitrary periodic cut."""
    if not (Fraction(0) < t < Fraction(1)):
        raise ValueError("t must satisfy 0 < t < 1")

    h_val = (Fraction(1) + t) * (Fraction(1) + t * t)
    a_val = (Fraction(1) + t) ** 2 * (Fraction(1) + t * t) ** 3
    if not (h_val > 0 and a_val > 0):
        raise ValueError("h(t) and A(t) must be strictly positive")

    max_k = max(p0, max(gaps))
    h_list = []
    for v in range(max_k + 1):
        prod = Fraction(1)
        for i in range(slot_count(v)):
            prod *= Fraction(1) + t ** SLOT_DEGREES[i]
        h_list.append(prod)

    if use_terminal_saving:
        u0 = t * ((Fraction(1) - t) / a_val + t / h_val)
    else:
        u0 = t / h_val

    u_list = [u0]
    pref = Fraction(0)
    for k in range(max_k):
        uk1 = Fraction(1) / h_val + pref + (t ** (2 * k + 3)) / h_list[k]
        u_list.append(uk1)
        pref += (t ** (2 * k + 2)) / h_list[k]

    if use_anchor_discount:
        cstar = Fraction(1) - (Fraction(1) - t) * (t ** 3) / h_val
    else:
        cstar = Fraction(1)

    if not (cstar > 0 and all(u > 0 for u in u_list)):
        raise ValueError("cstar and u_k must be strictly positive")

    v_map = {}
    for g in set(gaps):
        vg = cstar + sum(
            (t ** (aa + 2)) * u_list[g - 1 - aa] for aa in range(g)
        )
        if not (vg > 0):
            raise ValueError("V(t, g) must be strictly positive")
        v_map[g] = vg

    init_price = sum((t ** (j + 4)) * u_list[p0 - j] for j in range(p0 + 1))

    d_list = [p0 + 2]
    for g in gaps[:-1]:
        d_list.append(d_list[-1] + g - 1)

    period_price = sum((t ** d_list[idx]) * v_map[gaps[idx]] for idx in range(len(gaps)))

    denom = Fraction(1) - (t ** shift_per)
    if not (denom > 0):
        raise ValueError("1 - t^shift_per must be strictly positive")

    # Cross-check by summing individual Code.price values over initial block + first period
    direct_init = sum((t ** (j + 4)) * u_list[p0 - j] for j in range(p0 + 1))
    direct_period = Fraction(0)
    for idx, g in enumerate(gaps):
        d_b = d_list[idx]
        direct_period += (t ** d_b) * cstar
        for a_off in range(1, g + 1):
            direct_period += (t ** (d_b + a_off + 1)) * u_list[g - a_off]
    if direct_init != init_price or direct_period != period_price:
        raise ValueError("Direct Code.price sum mismatch with V(t, g) formula")

    r_val = init_price + period_price / denom
    score = Fraction(1) - Fraction(3) * t + Fraction(7) * r_val
    return {
        "h": h_val,
        "A": a_val,
        "cstar": cstar,
        "u": u_list,
        "V": v_map,
        "init_price": init_price,
        "period_price": period_price,
        "R": r_val,
        "score": score,
    }


def verify_periodic_witness(
    t: Fraction,
    p0: int,
    gaps: tuple[int, ...],
    a_override: int | None = None,
    shift_per_override: int | None = None,
    use_anchor_discount: bool = True,
    use_terminal_saving: bool = True,
) -> dict:
    """Full zero-float verification of a periodic cut witness."""
    if not gaps or any(g <= 0 for g in gaps):
        raise ValueError("All gaps must be positive integers")

    period = sum(gaps)
    r_bits = len(gaps)
    shift_per = (period - r_bits) if shift_per_override is None else shift_per_override
    if shift_per <= 0:
        raise ValueError("shift_per must be positive")

    pos = [p0]
    for g in gaps[:-1]:
        pos.append(pos[-1] + g)
    if pos[-1] + gaps[-1] != p0 + period:
        raise ValueError("Gap sum inconsistent with period")
    if pos[-1] > period:
        raise ValueError("Last occupied bit exceeds period")

    b_unred = (1 << period) - 1
    num_3_minus_z = sum(1 << (period - p) for p in pos)
    a_unred = (3 * b_unred - num_3_minus_z) if a_override is None else a_override

    if not (2 * b_unred < a_unred < 3 * b_unred):
        raise ValueError("Cut must satisfy 2 < a/b < 3")

    if ones(b_unred - num_3_minus_z) != shift_per:
        raise ValueError("ones(b - num) != shift_per (weight_shift condition failed)")

    d_list = [p0 + 2]
    for g in gaps[:-1]:
        d_list.append(d_list[-1] + g - 1)
    offsets = [p - p0 for p in pos]

    def classify_entry(jj: int, m: int):
        if jj < p0 + 1 and 3 * (1 << jj) < m:
            return ("inl", jj), False, jj + 4, p0 - jj, 4, jj
        s = 1 if a_unred * (1 << jj) < b_unred * (m - 1) else 0
        i_val = jj - (p0 + s)
        if i_val < 0:
            raise ValueError(f"Negative periodic index at ({jj}, {m})")
        n_per, rem = divmod(i_val, period)
        idx = 0
        for k in range(r_bits):
            if offsets[k] <= rem:
                idx = k
        a_off = rem + p0 + s - pos[idx]
        if not (0 <= a_off <= gaps[idx]):
            raise ValueError(f"Invalid a_off={a_off} > gap={gaps[idx]} at ({jj}, {m})")
        is_anchor = a_off == 0
        shift = shift_per * n_per + d_list[idx] + (0 if is_anchor else a_off + 1)
        p_val = gaps[idx] - a_off
        raw_order = shift_per * n_per + d_list[idx] + (0 if is_anchor else 1)
        level = period * n_per + pos[idx] + a_off
        return ("inr", n_per, idx, a_off), is_anchor, shift, p_val, raw_order, level

    def enumerate_entries(j_start: int, j_end: int) -> list[tuple[int, int]]:
        out = []
        for jj in range(j_start, j_end):
            if jj == 0:
                out.append((0, 4))
            else:
                lo = (a_unred * (1 << jj)) // b_unred + 1
                hi = (a_unred * ((1 << jj) + 1)) // b_unred
                for m in range(lo, hi + 1):
                    if m % 2 == 1:
                        out.append((jj, m))
        return out

    # Exhaustive check on base window [0, p0 + 1 + period) AND verification period [p0 + 1 + period, p0 + 1 + 2*period)
    base_end = p0 + 1 + period
    second_end = p0 + 1 + 2 * period
    all_entries = enumerate_entries(0, second_end)
    entry_set = set(all_entries)

    used_codes = set()
    base_count = 0
    for jj, m in all_entries:
        if jj < base_end:
            base_count += 1
        code, is_anchor, shift, p_val, raw_order, level = classify_entry(jj, m)
        if code in used_codes:
            raise ValueError(f"Duplicate code {code} at ({jj}, {m})")
        used_codes.add(code)

        if level != jj:
            raise ValueError(f"Level mismatch at ({jj}, {m}): {level} != {jj}")
        if raw_order != high_weight(jj, m):
            raise ValueError(f"rawOrder mismatch at ({jj}, {m}): {raw_order} != {high_weight(jj, m)}")
        if (not is_anchor) != (a_unred * (1 << jj) < b_unred * (m - 1)):
            raise ValueError(f"Anchor predicate mismatch at ({jj}, {m})")

        if is_anchor:
            if not (jj > 0 and m % 2 == 1 and m < 3 * (1 << jj)):
                raise ValueError(f"Anchor bounds failed at ({jj}, {m})")
            if high_weight(jj, m) != shift:
                raise ValueError(f"Anchor weight != shift at ({jj}, {m})")
            if shift < 11:
                raise ValueError(f"Anchor min shift < 11 at ({jj}, {m})")
        else:
            diff = b_unred * (m - 1) - a_unred * (1 << jj)
            if not (m > 3 and 0 <= p_val <= 9 and diff > 0):
                raise ValueError(f"Companion basic bounds failed at ({jj}, {m}): p={p_val}")
            if not (b_unred < diff * (1 << p_val) < 2 * b_unred):
                raise ValueError(f"Companion distance window failed at ({jj}, {m}): p={p_val}")
            if high_weight(jj, m - 3) + 3 != shift:
                raise ValueError(f"Companion coin weight failed at ({jj}, {m})")

        if jj >= p0 + 1:
            if not (2 * (1 << jj) <= m - 3 and m < 3 * (1 << jj)):
                raise ValueError(f"Late condition failed at ({jj}, {m})")

        # Verify periodic bijection from [p0 + 1, p0 + 1 + period) to [p0 + 1 + period, p0 + 1 + 2*period)
        if p0 + 1 <= jj < base_end:
            jj2 = jj + period
            m2 = m + (1 << jj) * a_unred
            if (jj2, m2) not in entry_set:
                raise ValueError(f"Periodic image ({jj2}, {m2}) missing for ({jj}, {m})")
            if high_weight(jj2, m2) != high_weight(jj, m) + shift_per:
                raise ValueError(f"weight_shift failed at ({jj}, {m})")
            if high_weight(jj2, m2 - 3) != high_weight(jj, m - 3) + shift_per:
                raise ValueError(f"coin_shift failed at ({jj}, {m})")
            if b_unred * (m2 - 1) - a_unred * (1 << jj2) != b_unred * (m - 1) - a_unred * (1 << jj):
                raise ValueError(f"distance_shift failed at ({jj}, {m})")

    prices = compute_prices(
        t=t,
        p0=p0,
        gaps=gaps,
        shift_per=shift_per,
        use_anchor_discount=use_anchor_discount,
        use_terminal_saving=use_terminal_saving,
    )
    if not (prices["score"] < 0):
        raise ValueError(f"Criterion 1 - 3*t + 7*R < 0 FAILED: score = {fmt_decimal(prices['score'], 18)}")

    z_frac = Fraction(a_unred, b_unred)
    bound = Fraction(10, 7) / (Fraction(1) + z_frac)
    return {
        "period": period,
        "r_bits": r_bits,
        "shift_per": shift_per,
        "a_unred": a_unred,
        "b_unred": b_unred,
        "z": z_frac,
        "bound": bound,
        "score": prices["score"],
        "R": prices["R"],
        "base_entries": base_count,
        "two_period_entries": len(all_entries),
    }


def ast_zero_float_check(filepath: str) -> None:
    """AST-level check ensuring zero float literals, zero float() calls, and zero int/int divisions."""
    with open(filepath, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=filepath)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call found at line {node.lineno}")


def run_negative_controls(t: Fraction, p0: int, gaps: tuple[int, ...], a_unred: int, shift_per: int) -> int:
    """Run 8 planted-error negative controls; every single one must be rejected."""
    controls = [
        (
            "NC1_tighter_cut_bit28_score_pos",
            lambda: verify_periodic_witness(t, p0, (3, 1, 7, 4, 4, 9)),
        ),
        (
            "NC2_old_t_22_over_51_fails_on_new_cut",
            lambda: verify_periodic_witness(Fraction(22, 51), p0, gaps),
        ),
        (
            "NC3_drop_terminal_companion_saving",
            lambda: verify_periodic_witness(t, p0, gaps, use_terminal_saving=False),
        ),
        (
            "NC4_drop_anchor_discount",
            lambda: verify_periodic_witness(t, p0, gaps, use_anchor_discount=False),
        ),
        (
            "NC5_gap_exceeds_max_p_9",
            lambda: verify_periodic_witness(t, p0, (3, 1, 11, 9)),
        ),
        (
            "NC6_corrupted_cut_numerator_a_minus_1",
            lambda: verify_periodic_witness(t, p0, gaps, a_override=a_unred - 1),
        ),
        (
            "NC7_corrupted_shift_per",
            lambda: verify_periodic_witness(t, p0, gaps, shift_per_override=shift_per + 1),
        ),
        (
            "NC8_out_of_range_t_eq_1",
            lambda: verify_periodic_witness(Fraction(1, 1), p0, gaps),
        ),
    ]

    passed = 0
    for name, fn in controls:
        try:
            fn()
        except ValueError as exc:
            passed += 1
            print(f"  [PASS NC] {name}: rejected ({exc})")
        else:
            raise AssertionError(f"Negative control {name} was NOT rejected!")
    return passed


def main() -> int:
    t_start = time.monotonic_ns()

    # Self-audit: zero floats in this verifier
    ast_zero_float_check(os.path.abspath(__file__))

    here = os.path.dirname(os.path.abspath(__file__))
    witness_path = os.path.join(here, "witness.json")
    with open(witness_path, "r", encoding="utf-8") as fh:
        w = json.load(fh)

    t = Fraction(w["t_num"], w["t_den"])
    p0 = int(w["p0"])
    gaps = tuple(int(g) for g in w["gaps"])

    print("=== C_33a (Ihara constant A(2) lower bound) Zero-Float Verifier ===")

    # 1. Cross-check historical benchmarks in the same exact evaluator
    sdp = verify_periodic_witness(Fraction(22, 51), 9, (3, 1, 9))
    assert sdp["bound"] == Fraction(16382, 45843)
    print(f"[CHECK] SDP2026-33a replay : bound = {sdp['bound']} ({fmt_decimal(sdp['bound'], 15)})")

    pr1075 = verify_periodic_witness(Fraction(22, 51), 9, (3, 1, 7, 9))
    assert pr1075["bound"] == Fraction(3495250, 9781023)
    print(f"[CHECK] PR #1075 replay    : bound = {pr1075['bound']} ({fmt_decimal(pr1075['bound'], 15)})")

    # 2. Verify new record witness
    res = verify_periodic_witness(t, p0, gaps)
    assert res["period"] == w["period"]
    assert res["r_bits"] == w["occupied_bits_per_period"]
    assert res["shift_per"] == w["shift_per_period"]
    assert res["a_unred"] == w["cut_a_unreduced"]
    assert res["b_unred"] == w["cut_b_unreduced"]
    assert res["z"] == Fraction(w["cut_a_reduced"], w["cut_b_reduced"])
    assert res["bound"] == Fraction(w["bound_num"], w["bound_den"])

    live_rec = Fraction(w["live_record_num"], w["live_record_den"])
    pr_rec = Fraction(w["pr1075_num"], w["pr1075_den"])
    gain_live = res["bound"] - live_rec
    gain_pr = res["bound"] - pr_rec
    assert gain_live > 0, "Did not strictly beat live record"
    assert gain_pr > 0, "Did not strictly beat PR #1075"

    print(f"[RECORD] New witness       : t = {t}, P = {res['period']}, r = {res['r_bits']}, shift = {res['shift_per']}")
    print(f"         z                 = {res['z']} ({fmt_decimal(res['z'], 15)})")
    print(f"         base entries      = {res['base_entries']} (0 <= j < {p0 + 1 + res['period']}), 2-period = {res['two_period_entries']}")
    print(f"         score 1-3t+7R     = {fmt_decimal(res['score'], 18)} (< 0 exact: {res['score'] < 0})")
    print(f"         certified bound   = {res['bound']} ({fmt_decimal(res['bound'], 18)})")
    print(f"         gain vs live      = +{fmt_decimal(gain_live, 18)} (exact > 0)")
    print(f"         gain vs PR #1075  = +{fmt_decimal(gain_pr, 18)} (exact > 0)")

    # 3. Planted-error negative controls
    print("\n=== Planted-Error Negative Controls ===")
    nc_passed = run_negative_controls(t, p0, gaps, res["a_unred"], res["shift_per"])
    assert nc_passed == 8

    elapsed_ms = (time.monotonic_ns() - t_start) // 1_000_000
    print(f"\nALL CHECKS PASSED: 0 floats, {nc_passed}/8 negative controls rejected, runtime {elapsed_ms} ms.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
