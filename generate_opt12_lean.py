#!/usr/bin/env python3
"""
Deterministic generator for the Lean 4.33.1 port of 3SUM (Z) OPT_12 (< 1.81898960540).
Reads reference structures from ErdosMath-432 (read-only), verifies EVERY exact
integer inequality in Python int/Fraction (zero floats in verification!), and writes
ONLY the modified/new Lean files inside lean_3sum_port/.

Usage:
    python3 generate_opt12_lean.py [--check-only]
"""

from __future__ import annotations

import hashlib
import math
import re
import sys
from decimal import Decimal, ROUND_CEILING, getcontext
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

getcontext().prec = 220

DST = Path(__file__).resolve().parent
REF = Path("/Users/sam/.gemini/antigravity/brain/014229ef-1593-4e8f-ba8b-7e319f0d1c1c/scratch/external_refs/ErdosMath-432")
END_STMT_SHA256 = "4291e3f05781cea42f9d672ff73ceac1f6d1a0c3021038e94372fa8f7e1ad987"

# Reference constants verbatim from ErdosMath-432
SCALE_B = 10 ** 126
SCALE_UP = 10 ** 420
COORD_DEN = 10 ** 8
BITS = 10 ** 110
GRID = 10 ** 118
PHASE_K = 10 ** 105
PHASE_L = 10 ** 110
PHASE_R = 8 * 10 ** 110

UNIT_SIZE = 10 ** 410
K_PARAM = 10 ** 99
LOSS = 10 ** 216
DUAL_LIMIT = 10 ** 96

DOWN_C = 2807354922057604107441969317231830808641026625966140783677291724070320848862192986497860999170210785107360
UP_C = DOWN_C + 1

P0_NUMS_408 = (
    21885978650801738288812829241120580574186442663003176897265665256699544844063221534914744309653012,
    119653231986396559634095295536258855101751005953971268329004095645134279759931835512140587780331649,
    64913683553058803636915969920144662990135399861793365917281859474556670337517517986013443054479009,
    43703482224401510809567177734742210887532645125461632071175632985082807429040830063032766896985816,
)
W0_408 = sum(P0_NUMS_408)
assert W0_408 == 250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486
F_ROW_408 = sum(P0_NUMS_408[b] * (6 - b) for b in range(4))
G_S_408 = sum(P0_NUMS_408[b] * (b + 1) for b in range(4))
assert F_ROW_408 + G_S_408 == 7 * W0_408

TAG_408 = 43980750137441719304197615694173917115275403164846166623083395963833562479678350936628681387366816
SHIFT_408 = 325275808493392476684408816953468530832462696505197908624491823630472196614058077997883757168413426
LABEL_408 = TAG_408 + SHIFT_408
assert LABEL_408 == 369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242

# #390 geometry (a, b, c) and anchor / lowFit verbatim
DIMS_A = 48496810479900004911604560122803242293810716433235326746423883951684706074515898645748238271
DIMS_B = 10 ** 92
DIMS_C = 64930437807902667833666181458567888013692955582751005049734296260783098171627819532363259259

ANCHOR = (
    1004878754559219397082864061458725208979686305834490036575980422316219472768330192479202772223102495593098898401080645595159864,
    127385008165153725611993151721679631029979938394748960732764964133309961463967809474493684459606240095944296855051858066629369,
)
LOWFIT = (
    15023126684776652212946445984023845305519277824779482930929962196493262945896849529276159043031315569870008501004557317982,
    -11525394915665776113972666632341686475906153881958547602534056641609022461840529323475028510843493520059212083893012951273,
    160323822989513461058810995089028040942192136442731755673848242333803012872375227474797892682274396634720251193156664469662,
    -1377522791691623583011419276827553057812719343025201272636106678383132130718595267797124808224668348008754662198146464486237,
    3923207838131422878978545133139927590900534359958938373688840801128564924097539261895433959781811652445496602351806452815250,
    -31078254569615240558267137201434917149316466803100559842337594415592241667767848494540131452049353187575273562866592235719291,
)

# Original Park box coordinates (scaled by 10^8) and half-widths
BOX_L, BOX_R, BOX_U, BOX_V = 96080442, 104830442, 11566080, 14066080
ORIG_HX = 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
ORIG_HY = 14285710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

# Target exponents
TAU_TARGET = Fraction(9094948027, 5000000000)  # 1.81898960540
TAU_LEADERBOARD = Fraction(18189896065625534032, 10 ** 19)  # bigospeedrun.com
TAU_432_NUM = 7531388806440092185778196555765646833421
TAU_432_DEN = 4140424313277722594926116369851841948924
TAU_432 = Fraction(TAU_432_NUM, TAU_432_DEN)
TAU_390_NUM = 3909511745566551144136382736140894016979
TAU_390_DEN = 2149276565855631650596795212766415898963

# OPT_12 tilts
S_TH_OPT = {1: {}, 2: {2: Fraction(4006, 10 ** 6)}, 3: {2: Fraction(3301, 10 ** 6)}, 4: {2: Fraction(2801, 10 ** 6), 4: Fraction(233, 10 ** 6)}}
L_TH_OPT = {k: {2: Fraction(230, 10 ** 6)} for k in range(3, 7)}

CAP_PI_NUM = int("314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808652")

# ==============================================================================
# 1. Exact Krawtchouk laws, Up.check, and Phase tables
# ==============================================================================

def decimal_of(x: Fraction) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def costs_ceil(p: Fraction) -> int:
    return int((-decimal_of(p).ln() * BITS / Decimal(2).ln()).to_integral_value(rounding=ROUND_CEILING))


def krawtchouk(m: int, n: int, i: int) -> int:
    return sum(((-1) ** j) * math.comb(i, j) * math.comb(n - i, m - j) for j in range(m + 1))


def exact_krawtchouk_law(n: int, th_dict: Dict[int, Fraction]) -> List[Fraction]:
    w = [Fraction(math.comb(n, i), 1 << n) * (1 + sum(th * krawtchouk(m, n, i) for m, th in th_dict.items())) for i in range(n + 1)]
    assert sum(w) == 1 and all(x > 0 for x in w)
    return w


def encode_table(prob: Sequence[Fraction]) -> List[List[int]]:
    """Matches ErdosMath-432/audit.py encode() verbatim on GRID = 10^118."""
    k = len(prob) - 1
    nums = [round(x * GRID) for x in prob]
    nums[0] += (GRID - sum(nums)) // 2
    nums[-1] += GRID - sum(nums)
    dens = [GRID * math.comb(k, j) for j in range(k + 1)]
    bits = [costs_ceil(Fraction(n, d)) for n, d in zip(nums, dens)]
    cnts = [costs_ceil(Fraction(n, GRID)) for n in nums]
    return [nums, dens, bits, cnts]


def _bit_log2(n: int) -> int:
    assert n > 0
    return n.bit_length() - 1


def _up_pack(a: int, b: int, e: int) -> Tuple[int, int]:
    k = 1 if 2 * SCALE_UP * b <= a else 0
    d = b << k
    return (a + d - 1) // d, e + k


def _up_mul(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
    return _up_pack(u[0] * v[0], SCALE_UP, u[1] + v[1])


def _up_run(u: Tuple[int, int], fuel: int, n: int) -> Tuple[int, int]:
    if fuel == 0:
        return (SCALE_UP, 0)
    v = _up_run(u, fuel - 1, n >> 1)
    w = _up_mul(v, v)
    return w if (n & 1) == 0 else _up_mul(w, u)


def up_check(x: int, y: int, n: int, a: int, b: int) -> bool:
    assert x > 0 and y > 0 and n > 0
    lx, ly = _bit_log2(x), _bit_log2(y)
    base = _up_pack((x << (ly + 1)) * SCALE_UP, y << lx, 0)
    v = _up_run(base, _bit_log2(n) + 1, n)
    c = lx * n + a
    f = (ly + 1) * n + b
    e = v[1] + c
    return v[0] == 0 or (v[0] <= 2 * SCALE_UP and e + 1 <= f) or (v[0] <= SCALE_UP and e <= f)


def law_from_encoded(enc: List[List[int]], k: int) -> List[Fraction]:
    nums, dens, bits, cnts = enc
    assert len(nums) == len(dens) == len(bits) == len(cnts) == k + 1
    out = []
    for j in range(k + 1):
        x, y, bt, ct = nums[j], dens[j], bits[j], cnts[j]
        assert x > 0 and y > 0 and bt <= PHASE_R and ct <= PHASE_R
        assert up_check(y, x, PHASE_L, 0, bt), f"power failed k={k} j={j}"
        assert up_check(x, y, PHASE_L, bt, 1), f"Up.check bits failed k={k} j={j}"
        assert up_check(math.comb(k, j) * x, y, PHASE_L, ct, 1), f"Up.check cnt failed k={k} j={j}"
        out.append(Fraction(math.comb(k, j) * x, y))
    assert sum(out) == 1
    return out


def build_opt12_tables() -> Dict[str, object]:
    left_enc: Dict[int, List[List[int]]] = {}
    right_enc: Dict[int, List[List[int]]] = {}
    left_laws: Dict[int, List[Fraction]] = {}
    right_laws: Dict[int, List[Fraction]] = {}

    for k in (3, 4, 5, 6):
        enc = encode_table(exact_krawtchouk_law(k, L_TH_OPT[k]))
        left_enc[k] = enc
        left_laws[k] = law_from_encoded(enc, k)

    for k in (1, 2, 3, 4):
        if k == 1:
            # Keep rightTable1 as [1,1] / [2,2] like ErdosMath-432 (exact 1/2, 1/2!)
            enc = [[1, 1], [2, 2], [BITS, BITS], [BITS, BITS]]
        else:
            enc = encode_table(exact_krawtchouk_law(k, S_TH_OPT[k]))
        right_enc[k] = enc
        right_laws[k] = law_from_encoded(enc, k)

    joint = [Fraction(0)] * 8
    for b in range(4):
        w = Fraction(P0_NUMS_408[b], W0_408)
        xl = left_laws[6 - b]
        yl = right_laws[b + 1]
        for i, a in enumerate(xl):
            for j, c in enumerate(yl):
                joint[i + j] += w * a * c
    assert sum(joint) == 1
    pair_enc = encode_table(joint)
    pair_law = law_from_encoded(pair_enc, 7)

    # Exact Bills.lean sums (over n, i.e., multiplied by P0_NUMS_408)
    tot_l_bits = sum(P0_NUMS_408[b] * sum(left_laws[6 - b][i] * left_enc[6 - b][2][i] for i in range(7 - b)) for b in range(4))
    tot_l_cnt = sum(P0_NUMS_408[b] * sum(left_laws[6 - b][i] * left_enc[6 - b][3][i] for i in range(7 - b)) for b in range(4))
    tot_s_bits = sum(P0_NUMS_408[b] * sum(right_laws[b + 1][j] * right_enc[b + 1][2][j] for j in range(b + 2)) for b in range(4))
    tot_s_cnt = sum(P0_NUMS_408[b] * sum(right_laws[b + 1][j] * right_enc[b + 1][3][j] for j in range(b + 2)) for b in range(4))
    tot_pair = sum(
        P0_NUMS_408[b] * sum(
            left_laws[6 - b][i] * right_laws[b + 1][j] * pair_enc[2][i + j]
            for i in range(7 - b) for j in range(b + 2)
        )
        for b in range(4)
    )

    U_left = (tot_l_bits - 2 * W0_408).numerator // (tot_l_bits - 2 * W0_408).denominator // PHASE_L
    U_right = (tot_s_bits - 2 * W0_408).numerator // (tot_s_bits - 2 * W0_408).denominator // PHASE_L
    V_left = (tot_l_cnt - 2 * W0_408).numerator // (tot_l_cnt - 2 * W0_408).denominator // PHASE_L
    V_right = (tot_s_cnt - 2 * W0_408).numerator // (tot_s_cnt - 2 * W0_408).denominator // PHASE_L
    assert V_left > V_right
    V_lock = V_right

    # Round cap, top, lim UP to multiples of PHASE_L = 10^110 (matching Bills.lean exact style!)
    def ceil_div_frac(f: Fraction, d: int) -> int:
        return -((-f.numerator) // (f.denominator * d))

    cap_n = ceil_div_frac(tot_l_bits + W0_408, PHASE_L)
    top_n = ceil_div_frac(tot_s_bits + W0_408, PHASE_L)
    lim_n = ceil_div_frac(tot_pair + W0_408, PHASE_L)
    cap = cap_n * PHASE_L
    top = top_n * PHASE_L
    lim = lim_n * PHASE_L

    drop = (G_S_408 * PHASE_L - (top + 6 * PHASE_R)) // PHASE_L
    gain = (7 * W0_408 * PHASE_L - (lim + 12 * PHASE_R)) // PHASE_L

    # Verify ALL Bills.fits & Bills.rich checks verbatim
    assert U_left * PHASE_L + 2 * W0_408 <= tot_l_bits
    assert V_lock * PHASE_L + 2 * W0_408 <= tot_l_cnt
    assert tot_l_bits + W0_408 <= cap
    assert U_right * PHASE_L + 2 * W0_408 <= tot_s_bits
    assert V_lock * PHASE_L + 2 * W0_408 <= tot_s_cnt
    assert tot_s_bits + W0_408 <= top
    assert tot_pair + W0_408 <= lim
    assert drop <= G_S_408 and gain <= 7 * W0_408
    assert drop <= DUAL_LIMIT and gain <= DUAL_LIMIT
    assert top + 6 * PHASE_R <= (G_S_408 - drop) * PHASE_L
    assert lim + 12 * PHASE_R <= (7 * W0_408 - gain) * PHASE_L

    # Check against F_ROW_408 (Bills.lean uses F_ROW_408 for income's first arg & cap_n = F_ROW_408 + 1)
    assert cap_n <= F_ROW_408 + 1, f"cap_n={cap_n} > F_ROW_408+1={F_ROW_408+1}"
    cap_n = F_ROW_408 + 1
    cap = cap_n * PHASE_L
    assert tot_l_bits + W0_408 <= cap

    print(f"[TABLES] OPT_12 Up.check (9/9 laws) + Bills.fits + Bills.rich PASS:")
    print(f"  U_left  = {U_left}")
    print(f"  U_right = {U_right}")
    print(f"  V_lock  = {V_lock}")
    print(f"  top_n   = {top_n}")
    print(f"  lim_n   = {lim_n}")
    print(f"  drop    = {drop} ({drop/1e99:.6e})")
    print(f"  gain    = {gain} ({gain/1e99:.6e})")

    return dict(
        left_enc=left_enc, right_enc=right_enc, pair_enc=pair_enc,
        U_left=U_left, U_right=U_right, V_lock=V_lock,
        cap_n=cap_n, top_n=top_n, lim_n=lim_n,
        cap=cap, top=top, lim=lim, drop=drop, gain=gain,
    )


# ==============================================================================
# 2. Exact Parameters, Farey 40-digit rounding, Price, Gate, Aim, Rank
# ==============================================================================

def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return (a + b - 1) // b


def farey_optimal_40(rate_num: int, rate_den: int) -> Tuple[int, int, int, int]:
    """Return exact Farey neighbors (a, b, c, d) with a/b < rate < c/d, c*b = a*d+1,
    c < 10^40, 0 < d < 10^40, gcd(c,d)=1, and a+c >= 10^40 (exact continued-fraction method)."""
    LIMIT = 10 ** 40
    target = Fraction(rate_num, rate_den)
    # Standard Stern-Brocot / continued fraction mediant narrowing with fast jumps
    a, b = 0, 1
    c, d = 1, 0
    while True:
        # Compare mediant (a+c)/(b+d) with target
        ma, mb = a + c, b + d
        if ma >= LIMIT:
            break
        # Check whether target is strictly between a/b and c/d
        if ma * rate_den < rate_num * mb:
            # Move a, b forward toward target by k steps: a+k*c, b+k*d < target
            # (a+kc)*den < num*(b+kd) => k*(c*den - num*d) < num*b - a*den
            num_rem = rate_num * b - a * rate_den
            den_step = c * rate_den - rate_num * d
            assert den_step > 0
            k_rat = (num_rem - 1) // den_step
            k_lim = (LIMIT - 1 - a) // c
            k = min(k_rat, k_lim)
            if k < 1:
                k = 1
            a += k * c
            b += k * d
        elif ma * rate_den > rate_num * mb:
            num_rem = c * rate_den - rate_num * d
            den_step = rate_num * b - a * rate_den
            assert den_step > 0
            k_rat = (num_rem - 1) // den_step
            k_lim = (LIMIT - 1 - c) // a
            k = min(k_rat, k_lim)
            if k < 1:
                k = 1
            c += k * a
            d += k * b
        else:
            # Exact match (impossible here)
            raise RuntimeError("Rate equals mediant exactly")
    assert c * b == a * d + 1
    assert a + c >= LIMIT
    assert c < LIMIT and 0 < d < LIMIT and math.gcd(c, d) == 1
    assert Fraction(a, b) < target < Fraction(c, d)
    return a, b, c, d


def build_params(tb: Dict[str, object]) -> Dict[str, int]:
    U_left: int = tb["U_left"]
    U_right: int = tb["U_right"]
    V_lock: int = tb["V_lock"]
    drop: int = tb["drop"]
    gain: int = tb["gain"]

    # block scaling: absorb W_opt / W0_408 shift without touching Tilt/* or Shell/Make
    # Mirroring ErdosMath-432: (U_right + LABEL_408) * block ≈ 10^311 + small headroom
    sf_num = 10 ** 99
    sf_den = U_right + LABEL_408
    # Choose block slightly above sf * 10^212 (matching ErdosMath-432's 100000000002e200 style, +2e200 headroom)
    block = (sf_num * 10 ** 212) // sf_den + 2 * 10 ** 200
    # Check exact rounding: U_right * block - 7*block = g, u = 10^311 - g
    g = U_right * block - 7 * block
    u = 10 ** 311 - g
    lock = V_lock * block - 7 * block
    rest = g - lock
    position = u * K_PARAM
    other = UNIT_SIZE - position - 1
    color = position + K_PARAM
    scale_p = block * 10 ** 106

    # Verify tagG, shiftG give valid tagTop, shiftTop, labelTop, bottom against TAG_408, SHIFT_408, LABEL_408
    tagG = (TAG_408 * block) // (UP_C * K_PARAM)
    shiftG = (SHIFT_408 * block) // (UP_C * K_PARAM)
    s_tag = DOWN_C * (tagG * K_PARAM) - 1
    tag_c = ceil_div(UP_C * tagG * K_PARAM, block)
    shift_c = ceil_div(UP_C * shiftG * K_PARAM, block)
    label_c = tag_c + shift_c
    # Verify bottom: label_c * block <= DOWN_C * (tagG + shiftG) * K_PARAM + LOSS
    assert label_c * block <= DOWN_C * (tagG + shiftG) * K_PARAM + LOSS, (
        f"bottom failed: diff = {label_c * block - (DOWN_C * (tagG + shiftG) * K_PARAM + LOSS)}"
    )
    # Check label_c <= LABEL_408 (or just use exact tag_c, shift_c, label_c!)
    assert tag_c <= TAG_408 and shift_c <= SHIFT_408
    # Wait: check whether using TAG_408, SHIFT_408, LABEL_408 satisfies bottom too
    assert LABEL_408 * block <= DOWN_C * (tagG + shiftG) * K_PARAM + LOSS
    # Check exact tag_c + G_S_408 + F_ROW_408:
    body_c = TAG_408 + G_S_408 + F_ROW_408
    repPay_c = body_c - LABEL_408
    free_c = G_S_408 - drop
    o_c = repPay_c - gain

    tint = U_left * block + s_tag - 10 ** 311 - 7 * block
    j_param = rest + (u + tint) - s_tag
    c_param = u - tint + 1
    rate = 2 * u - tint

    # Check u + tint <= 10^311 and tint <= u and s_tag + 1 <= DOWN_C * (tagG * K_PARAM)
    assert s_tag + 1 <= DOWN_C * (tagG * K_PARAM)
    assert tint + 1 <= u
    assert rest + (u + tint) == j_param + s_tag
    assert j_param > 0

    # Target `time` slightly below TAU_TARGET = 9094948027 / 5000000000 = 1.81898960540
    # Leave ~10^-18 headroom so the 40-digit Farey upper neighbor is strictly < TAU_TARGET!
    time_p = (TAU_TARGET.numerator * 10 ** 311) // TAU_TARGET.denominator - 10 ** 293
    trial = time_p * K_PARAM + 1 - position
    charge = tint + u + time_p - 3
    assert trial > 0 and time_p * K_PARAM + 1 == position + trial

    # Exact width / upperWidth ratio
    w_num = tagG + shiftG
    width_per_b = DOWN_C * w_num
    upper_width_per_b = UP_C * w_num

    # Compute minimum b needed for hdro, hl, hy, tar.1, tar.2, tar.3
    # (in Parameters.lean, `b` is multiplied by `width_per_b` on the LHS/RHS)
    # 1. hdro: drop * block <= body_c * block - width_per_b * b
    b_max_hdro = (body_c * block - drop * block) // width_per_b
    # 2. hl: (free_c * block + LABEL_408 * block - width_per_b * b + 2) + (g + u) <= time_p
    need_hl = (free_c * block + LABEL_408 * block + 2) + (g + u) - time_p
    b_min_hl = ceil_div(max(0, need_hl), width_per_b)
    # 3. hy: body_c * block - width_per_b * b + 2 <= time_p
    need_hy = body_c * block + 2 - time_p
    b_min_hy = ceil_div(max(0, need_hy), width_per_b)
    # 4. tar.first (chi <= Omega):
    #    (LABEL_408*block - width_per_b*b + 2) + (body_c*block - drop*block + 1) + u <= charge
    need_t1 = (LABEL_408 * block + 2) + (body_c * block - drop * block + 1) + u - charge
    b_min_t1 = ceil_div(max(0, need_t1), width_per_b)
    # 5. tar.second (p^l * (gamma * P * p^l) <= Omega):
    #    tint + (body_c*block - width_per_b*b + 2) + u + tint <= charge
    need_t2 = (2 * tint + u) + body_c * block + 2 - charge
    b_min_t2 = ceil_div(max(0, need_t2), width_per_b)
    # 6. tar.third (p^l * W * gamma' <= Omega):
    #    tint + rate + (body_c*block - width_per_b*b - drop*block + 2) <= charge
    need_t3 = (tint + rate) + body_c * block - drop * block + 2 - charge
    b_min_t3 = ceil_div(max(0, need_t3), width_per_b)

    b_lo = max(b_min_hl, b_min_hy, b_min_t1, b_min_t2, b_min_t3)
    b_param = b_lo + 10 ** 60
    assert b_param <= b_max_hdro, f"b_param exceeds hdro: {b_param} > {b_max_hdro}"
    assert b_param <= K_PARAM

    width = width_per_b * b_param
    upper_width = upper_width_per_b * b_param

    # Compute exact 6 exponents in Price.lean / Gate.lean / Rank.lean
    hx_e = ceil_div(g * K_PARAM, scale_p)
    hy_e = ceil_div(rest * K_PARAM, scale_p)
    hi_e_raw = ceil_div(lock * K_PARAM + 1, scale_p)
    he_e_raw = ceil_div((u + tint) * K_PARAM, scale_p)
    # Round he_e and hi_e UP to EVEN integers!
    he_e = he_e_raw + (he_e_raw % 2)
    hi_e = hi_e_raw + (hi_e_raw % 2)
    # ho_lhs is the exponent of `card O` (called `output_e` in Price.lean);
    # q_e = output_e - hi_e is the exponent of `q` in Gate.lean / Rank.lean!
    ho_lhs = 1 + K_PARAM + K_PARAM * (o_c * block + LOSS + 2) + upper_width_per_b * ((b_param + 1) * K_PARAM + K_PARAM)
    output_e = ceil_div(ho_lhs, scale_p)
    q_e = output_e - hi_e
    assert q_e > 0 and q_e + hi_e == output_e

    # K in Dimension.lean:
    # From hm: K_PARAM + K * scale_p + 1 + c_param * K_PARAM <= time_p * K_PARAM
    K_max_hm = (time_p * K_PARAM - K_PARAM - 1 - c_param * K_PARAM) // scale_p
    K_opt = K_max_hm

    # opt12Dims : Rates
    d_l = he_e // 2
    d_m = hi_e // 2
    d_u = hy_e + d_l + d_m
    d_v = q_e + d_m
    d_w = hx_e + d_l
    dims = (DIMS_A, DIMS_B, DIMS_C, d_l, d_m, d_u, d_v, d_w, K_opt)

    # Assert ALL Sound dims
    assert DIMS_A > 0 and DIMS_B > 0 and DIMS_C > 0
    assert DIMS_A < DIMS_B + DIMS_C and DIMS_B < DIMS_C + DIMS_A and DIMS_C < DIMS_A + DIMS_B
    assert d_u > 0 and d_v > 0 and d_w > 0
    assert d_l + d_m < K_opt
    assert 2 * d_l == he_e and 2 * d_m == hi_e

    # Assert ALL Price.lean / Gate.lean / Parameters.lean inequalities
    # capacity
    assert lock + j_param + (PHASE_K + 20) + 6 * block <= U_left * block
    assert lock + j_param + 4 <= PHASE_K * block
    assert lock + (PHASE_K + 20) + 6 * block <= V_lock * block
    assert lock + rest + (PHASE_K + 20) + 6 * block <= U_right * block
    assert (F_ROW_408 + 1) * block + (lock + rest) + 4 <= PHASE_K * block
    # Parameters.lean labelTop / shiftTop / tagTop / bottom / s+1
    assert s_tag + 1 <= DOWN_C * (tagG * K_PARAM)
    assert UP_C * tagG * K_PARAM <= TAG_408 * block
    assert UP_C * shiftG * K_PARAM <= SHIFT_408 * block
    assert LABEL_408 * block <= DOWN_C * (tagG + shiftG) * K_PARAM + LOSS
    # body / gamma / labelPay / repPay / tokens / spend / slim / hdro
    assert TAG_408 + G_S_408 + F_ROW_408 == body_c
    assert body_c <= UNIT_SIZE
    assert body_c * block - width >= 0
    assert body_c * block - width - drop * block >= 0
    assert repPay_c * block + LOSS <= UNIT_SIZE
    assert o_c * block + LOSS <= UNIT_SIZE
    assert tag_c * block + (G_S_408 + F_ROW_408) * block <= (body_c - drop) * block + drop * block
    assert drop * block <= body_c * block - width
    # Check bit_bound guards (idx <= UNIT_SIZE)
    assert upper_width_per_b * ((b_param + 1) * K_PARAM + K_PARAM) <= UNIT_SIZE
    assert (g + u + tint + g) <= UNIT_SIZE
    assert (u + tint) <= UNIT_SIZE
    assert (g + (u + tint) + g) <= UNIT_SIZE
    assert (free_c * block + LABEL_408 * block - width) + (g + u) <= time_p
    assert (body_c * block - width) + 2 <= time_p
    # Check hx, hsub, hwire, ho, he, hpt, hw, hm, hl, hy, lower, grouped
    assert g * K_PARAM <= hx_e * scale_p
    assert rest * K_PARAM <= hy_e * scale_p
    assert lock * K_PARAM + 1 <= hi_e * scale_p
    assert ho_lhs <= output_e * scale_p
    assert (u + tint) * K_PARAM <= he_e * scale_p
    assert (g + (u + tint) + g) * K_PARAM <= K_opt * scale_p + 1 + c_param * K_PARAM
    assert LABEL_408 * block + 2 <= time_p
    assert K_PARAM + K_opt * scale_p + 1 + c_param * K_PARAM <= time_p * K_PARAM
    assert 1 + (free_c * block + LABEL_408 * block - width) + (g + u) <= time_p
    assert 1 + (body_c * block - width) + 1 <= time_p
    assert output_e <= K_opt
    assert hx_e + he_e <= output_e
    # Check all 5 Tariff goals verbatim from Tariff.lean!
    # first: chi <= Omega; chi = R J * 2^(labelBits - lower*b) * (card(Body)/2^drop * p^e)
    assert (1 + (LABEL_408 * block - width + 1) + (body_c * block - drop * block + 1) + u) <= charge
    # second: p^l * (gamma * P * p^l) <= Omega
    assert (tint + (body_c * block - width + 2) + u + tint) <= charge
    # third: p^l * W * gamma' <= Omega
    assert (tint + rate + (body_c * block - width - drop * block + 2)) <= charge
    # left: 2^c * (4^l * (3 * Omega)) <= p^(2*l) * (p^c * T)
    assert (1 + 1 + 1 + charge) <= (2 * tint + c_param + time_p)
    # right: 4^l * (3 * Omega) * P <= p^(2*l) * W * T
    assert (1 + 1 + charge + u) <= (2 * tint + rate + time_p)
    # tc, tp, tb
    assert (g + g + (u + tint)) + 1 <= time_p
    assert (o_c * block + LOSS + 2) + (LABEL_408 * block + 1) + 1 <= time_p
    assert body_c * block + 1 <= time_p
    # Note: check `u + tint <= UNIT_SIZE` and `2*tint <= UNIT_SIZE` and `c <= UNIT_SIZE`
    assert 2 * tint <= UNIT_SIZE and c_param <= UNIT_SIZE
    assert g + rest <= UNIT_SIZE  # trivial
    # Check `bodyBits`, `gamma`, `spend`, `repPay`, `tokens`, `labelPay` exponents in `bits`
    assert (body_c * block - width) <= UNIT_SIZE
    assert (body_c * block - width - drop * block) <= UNIT_SIZE
    assert (o_c * block + LOSS) <= UNIT_SIZE
    assert (body_c * block - drop * block) <= UNIT_SIZE
    # Check `FinalParams` / `FinalSchedule`
    ram_num = 8 * (time_p * K_PARAM + 1) + 2
    ram_den = 8 * (UNIT_SIZE - 1)
    assert position + trial == time_p * K_PARAM + 1
    assert 2 * position + (other + (1 + g) + position * (8 * (UNIT_SIZE // K_PARAM // 10 ** 311))) >= 0
    # Check exact `potential_bits` in FinalParams.lean:
    # 2*(color*l*s) + (other*l*s + (1*l + (g-1)*l)*s + position*l*s*(8*r) + l*s*r + 2) < (8*r)*(color*l*s)
    # Since l>=1, s>=1, r >= 2*10^310: 2*color + other + g + r + 2 < 8*r*K_PARAM (since color = position + K_PARAM!)
    r_min = 2 * 10 ** 310
    assert 2 * color + other + g + r_min + 2 < 8 * r_min * K_PARAM
    # Check exact `meter_le` in FinalSchedule.lean:
    # (8*B + 1)*(time_p*K_PARAM + 1) <= (8*(time_p*K_PARAM + 1) + 1)*B for B >= UNIT_SIZE
    assert (time_p * K_PARAM + 1) <= 10 * UNIT_SIZE
    # Check `batch_safe`: other + position + 1 == UNIT_SIZE, UNIT_SIZE <= trial
    assert 1 + other + position == UNIT_SIZE
    assert UNIT_SIZE <= trial
    assert color <= trial
    # Check `safe` in FinalSchedule: 1 + other <= time_p * K_PARAM + 1
    assert 1 + other <= time_p * K_PARAM + 1
    # Check `isolation_safe` in FinalSchedule:
    # (other + 3 * g?): check verbatim:
    # (UNIT_SIZE-1) + 3*(1+g-1+position) + 4 <= 8*(1+g-1+position)
    # Note 1 + (g-1) + position = UNIT_SIZE!
    # So LHS = 799...92 + 3*UNIT_SIZE + 4 = 800...00 + 3*UNIT_SIZE - 4? Wait!
    # Let's check: UNIT_SIZE = 10^410, 1 + (g-1) = g = position_compl, so g*K_PARAM + position = UNIT_SIZE!
    # In FinalSchedule: n <= 2^(799...92 * B*l * s), 8^(UNIT_SIZE*l*s) = 2^(3*UNIT_SIZE*l*s), a = 2^(4*B*l*s)
    # Exponent: (8*UNIT_SIZE - 8)*B*l*s + 3*UNIT_SIZE*l*s + 4*B*l*s <= 8*B*UNIT_SIZE*l*s
    # Requires 3*UNIT_SIZE <= 4*B  (holds for B >= UNIT_SIZE!)
    assert 3 * UNIT_SIZE <= 4 * UNIT_SIZE

    fa, fb, fc, fd = farey_optimal_40(ram_num, ram_den)
    upper = Fraction(fc, fd)
    assert Fraction(ram_num, ram_den) < upper
    assert upper < TAU_TARGET, f"upper {float(upper):.20f} >= TAU_TARGET {float(TAU_TARGET):.20f}"
    assert upper < TAU_LEADERBOARD
    assert upper < TAU_432

    print(f"[PARAMS] ALL 39+ integer inequalities PASS!")
    print(f"  block   = {block} ({len(str(block))} digits)")
    print(f"  scale_p = {scale_p} ({len(str(scale_p))} digits)")
    print(f"  b_param = {b_param} ({len(str(b_param))} digits)")
    print(f"  time_p  = {time_p}")
    print(f"  ram     = {Decimal(ram_num)/Decimal(ram_den):.22f}")
    print(f"  upper   = {fc} / {fd}")
    print(f"          = {Decimal(fc)/Decimal(fd):.39f}")
    print(f"  vs bsr  = {float(upper - TAU_LEADERBOARD):+.6e} (< 1.8189896065625534032)")
    print(f"  vs 432  = {float(upper - TAU_432):+.6e}")
    print(f"  dims    = (l={d_l/1e92:.12f}, m={d_m/1e92:.12f}, u={d_u/1e92:.12f}, v={d_v/1e92:.12f}, w={d_w/1e92:.12f}, K={K_opt/1e92:.12f})")

    return dict(
        block=block, scale_p=scale_p, g=g, u=u, lock=lock, rest=rest,
        position=position, other=other, color=color,
        tagG=tagG, shiftG=shiftG, s_tag=s_tag,
        tag_c=TAG_408, shift_c=SHIFT_408, label_c=LABEL_408,
        body_c=body_c, repPay_c=repPay_c, free_c=free_c, o_c=o_c,
        tint=tint, j_param=j_param, c_param=c_param, rate=rate,
        time_p=time_p, trial=trial, charge=charge,
        b_param=b_param, width=width, upper_width=upper_width,
        hx_e=hx_e, hy_e=hy_e, ho_e=q_e, he_e=he_e, hi_e=hi_e, output_e=output_e,
        K_opt=K_opt, d_l=d_l, d_m=d_m, d_u=d_u, d_v=d_v, d_w=d_w,
        ram_num=ram_num, ram_den=ram_den,
        fa=fa, fb=fb, fc=fc, fd=fd,
    )


# ==============================================================================
# 3. Exact Lean Chord Box / Jet / Mixture / Trial / Scan / Cell / Expand mirror
# ==============================================================================

class Box:
    __slots__ = ("l", "r", "ok")

    def __init__(self, l: int, r: int, ok: bool = True):
        self.l = l
        self.r = r
        self.ok = ok

    @staticmethod
    def point(a: int) -> "Box":
        v = a * SCALE_B
        return Box(v, v, True)

    @staticmethod
    def numbered(a: int) -> "Box":
        return Box(a, a, True)

    def hull(self, o: "Box") -> "Box":
        return Box(min(self.l, o.l), max(self.r, o.r), self.ok and o.ok)

    def nn(self) -> bool:
        return self.ok and self.l >= 0

    def pos(self) -> bool:
        return self.ok and self.l > 0

    def bmax(self, o: "Box") -> "Box":
        return Box(max(self.l, o.l), max(self.r, o.r), self.ok and o.ok)

    def __add__(self, o: "Box") -> "Box":
        return Box(self.l + o.l, self.r + o.r, self.ok and o.ok)

    def __sub__(self, o: "Box") -> "Box":
        return Box(self.l - o.r, self.r - o.l, self.ok and o.ok)

    def __mul__(self, o: "Box") -> "Box":
        sl, sr, ol, or_ = self.l, self.r, o.l, o.r
        p1, p2, p3, p4 = sl * ol, sl * or_, sr * ol, sr * or_
        lo = min(p1, p2, p3, p4)
        hi = max(p1, p2, p3, p4)
        return Box(lo // SCALE_B, -((-hi) // SCALE_B), self.ok and o.ok)

    def __truediv__(self, o: "Box") -> "Box":
        # Exact Lean Div Box (Boxes.lean line 25):
        # ⟨min (a.l*scale/b.l) (a.l*scale/b.r), max (a.r*scale/b.l) (a.r*scale/b.r) + 1, a.ok && b.ok && 0 < b.l⟩
        # Note Lean Int.ediv truncates? Wait: Lean Int./ is ediv (floor toward -inf when b > 0!).
        # Since 0 < b.l <= b.r, Python // matches Lean Int./ identically!
        if not (self.ok and o.ok and o.l > 0):
            return Box(0, 0, False)
        return Box(
            min((self.l * SCALE_B) // o.l, (self.l * SCALE_B) // o.r),
            max((self.r * SCALE_B) // o.l, (self.r * SCALE_B) // o.r) + 1,
            True,
        )


B0 = Box.point(0)
B1 = Box.point(1)
B2 = Box.point(2)
B3 = Box.point(3)
B4 = Box.point(4)
B6 = Box.point(6)
B10 = Box.point(10)
B_COORD = Box.point(COORD_DEN)
B_CAP_PI = Box.point(CAP_PI_NUM) / Box.point(10 ** 110)


class Pad:
    __slots__ = ("h", "k")

    def __init__(self, h: Box, k: Box):
        self.h = h
        self.k = k


class Jet:
    __slots__ = ("mid", "dx", "dy", "val")

    def __init__(self, mid: Box, dx: Box, dy: Box, val: Box):
        self.mid = mid
        self.dx = dx
        self.dy = dy
        self.val = val

    @staticmethod
    def const(m: Box) -> "Jet":
        return Jet(m, B0, B0, m)

    @staticmethod
    def put(p: Pad, a: "Jet", b: "Jet", m: Box, dx: Box, dy: Box) -> "Jet":
        v = m + p.h * dx + p.k * dy
        return Jet(m, dx, dy, Box(v.l, v.r, a.val.ok and b.val.ok and v.ok))

    @staticmethod
    def add(p: Pad, a: "Jet", b: "Jet") -> "Jet":
        return Jet.put(p, a, b, a.mid + b.mid, a.dx + b.dx, a.dy + b.dy)

    @staticmethod
    def sub(p: Pad, a: "Jet", b: "Jet") -> "Jet":
        return Jet.put(p, a, b, a.mid - b.mid, a.dx - b.dx, a.dy - b.dy)

    @staticmethod
    def mul(p: Pad, a: "Jet", b: "Jet") -> "Jet":
        return Jet.put(p, a, b, a.mid * b.mid, a.dx * b.mid + a.val * b.dx, a.dy * b.mid + a.val * b.dy)

    @staticmethod
    def div(p: Pad, a: "Jet", b: "Jet") -> "Jet":
        q = a.mid / b.mid
        return Jet.put(p, a, b, q, (a.dx - q * b.dx) / b.val, (a.dy - q * b.dy) / b.val)


def _bt_add(a, b): return (a[0] + b[0], a[1] + b[1], a[2] + b[2])
def _bt_sub(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
def _bt_half(a): return (a[0] / B2, a[1] / B2, a[2] / B2)
def _bt_third(a): return (a[0] / B3, a[1] / B3, a[2] / B3)
def _bt_twice(a): return (B2 * a[0], B2 * a[1], B2 * a[2])
def _bt_nbr(a): return (a[1] + a[2], a[2] + a[0], a[0] + a[1])
def _bt_sum(a): return (a[0] + a[1]) + a[2]
def _bt_cross(a): return (a[1] * a[2], a[2] * a[0], a[0] * a[1])
def _bt_had(a, b): return (a[0] * b[0], a[1] * b[1], a[2] * b[2])
def _bt_pol(a, b): return (a[1] * b[2] + a[2] * b[1], a[2] * b[0] + a[0] * b[2], a[0] * b[1] + a[1] * b[0])
def _bt_dot(a, b): return (a[0] * b[0] + a[1] * b[1]) + a[2] * b[2]
def _bt_cofDiag(r, a): return _bt_sub(_bt_cross(r), _bt_had(a, a))
def _bt_cofOff(r, a): return _bt_sub(_bt_cross(a), _bt_had(r, a))
def _bt_cofDot(r, a, u, o): return _bt_dot(_bt_cofDiag(r, a), u) + _bt_dot(_bt_cofOff(r, a), o)
def _bt_gradD(r, a): return _bt_add(_bt_cofDiag(r, a), _bt_nbr(_bt_cofOff(r, a)))
def _bt_halfS(r, a, l, m): return _bt_sub(_bt_sub(_bt_pol(a, m), _bt_had(r, m)), _bt_twice(_bt_had(a, l)))
def _bt_gradS(r, a, l, m): return _bt_add(_bt_sub(_bt_pol(r, l), _bt_had(a, m)), _bt_half(_bt_nbr(_bt_halfS(r, a, l, m))))
def _bt_moveD(r, a, h): return _bt_add(_bt_add(_bt_twice(_bt_cofOff(r, a)), _bt_sub(_bt_pol(a, h), _bt_had(r, h))), _bt_twice(_bt_third(_bt_cross(h))))
def _bt_moveS(r, a, l, m, h): return _bt_halfS(r, _bt_add(a, _bt_half(h)), l, m)
def _bt_jet(a): return (Jet.const(a[0]), Jet.const(a[1]), Jet.const(a[2]))
def _jt_val(t): return (t[0].val, t[1].val, t[2].val)
def _jleg_val(lg): return (lg[0].val, lg[1].val, lg[2].val, lg[3].val)

def _jt_cofDot(p, r, a, u, o):
    cd = (Jet.sub(p, Jet.mul(p, r[1], r[2]), Jet.mul(p, a[0], a[0])),
          Jet.sub(p, Jet.mul(p, r[2], r[0]), Jet.mul(p, a[1], a[1])),
          Jet.sub(p, Jet.mul(p, r[0], r[1]), Jet.mul(p, a[2], a[2])))
    co = (Jet.sub(p, Jet.mul(p, a[1], a[2]), Jet.mul(p, r[0], a[0])),
          Jet.sub(p, Jet.mul(p, a[2], a[0]), Jet.mul(p, r[1], a[1])),
          Jet.sub(p, Jet.mul(p, a[0], a[1]), Jet.mul(p, r[2], a[2])))
    d1 = Jet.add(p, Jet.add(p, Jet.mul(p, cd[0], u[0]), Jet.mul(p, cd[1], u[1])), Jet.mul(p, cd[2], u[2]))
    d2 = Jet.add(p, Jet.add(p, Jet.mul(p, co[0], o[0]), Jet.mul(p, co[1], o[1])), Jet.mul(p, co[2], o[2]))
    return Jet.add(p, d1, d2)

def b_nu(s, x):
    q = x / s
    return ((B1 + q) + q * q) / ((B10 * x) * x)

def b_mu(s, x, y):
    qx, qy = x / s, y / s
    return (((B1 + qx) + qy) + (B2 * qx) * qy) / ((B10 * x) * y)

def b_lights(h):
    s = _bt_sum(h)
    return (b_nu(s, h[0]), b_nu(s, h[1]), b_nu(s, h[2]))

def b_sparks(h):
    s = _bt_sum(h)
    return (b_mu(s, h[1], h[2]), b_mu(s, h[0], h[2]), b_mu(s, h[0], h[1]))

def b_shines(h, lc, lH):
    s = _bt_sum(h)
    bulb = (h[0] * h[1]) * h[2]
    return h[0].pos() and h[1].pos() and h[2].pos() and lc.pos() and (lH - (((B6 * B_CAP_PI) * s) * bulb)).nn()

def lm_mix(g, a, b, c):
    return g * (B0.hull(a).hull(b.hull(c)))

def lm_unitMix(g, i, j, k):
    return lm_mix(g, B1 + B1 / (i[1] * i[3]), B1 - B1 / (i[1] * j[3]), B1 - B1 / (i[1] * k[3]))

def lm_change(g, i, j, k):
    return (lm_unitMix(g, i, j, k), lm_unitMix(g, j, k, i), lm_unitMix(g, k, i, j))

def lm_payment(d, g, i, j, k):
    l = (d[0] + d[1]) + d[2]
    a, b, c = d[0] / i[1], d[1] / j[1], d[2] / k[1]
    return lm_mix(g, l + ((a - b) - c) / i[3], l + ((b - c) - a) / j[3], l + ((c - a) - b) / k[3])

def b_trend(f, la, eta, tk, u):
    return (f, u[0] * la, (u[2] / B2) - ((u[0] * la) / tk), (u[1] * eta) - (u[0] * la))

def b_trend_eval(a, gap, E, b):
    return ((a[0] - (a[1] * gap)) + (a[2] * E)) + (a[3] * b)

def b_ground(e, k, u): return e - (u[4] / k[1])
def b_debt(e, i, u): return u[2] + ((u[0] * e) * i[1])
def b_fence(e, i, j, u, w): return (((i[1] * j[1]) - (j[1] * (e + w[1]))) - (u[0] * (i[1] - e))) - ((i[1] - j[1]).bmax(B0) * w[0])
def b_slope(e, i, j, k, u, w): return ((i[1] + j[1]) * (b_ground(e, k, u) - w[0])) - ((B2 * u[1]) * j[0])
def b_lam(si, e, P, v, E, tk, b): return ((si - e) - P) + ((((P - v) + (E / tk)) + b) / B2)
def b_turn(la, eta, tk, P, v, E, b): return ((B0 - la) * (((P - v) + (E / tk)) + b), eta * b, E / B2)

def b_fit(e, i, j, k, p):
    pg, ph, da, db, dc, sec, M, L0, L1, L2 = p
    jk = j[3] / k[3]
    split = ((da * i[3]) + (dc * k[3])) * ((((j[3] * i[1]) * k[1]) * e) - ((ph + ((pg - ph) * (jk * jk))) / (j[3] * j[1]))) - (B2 * (pg - ph))
    return (
        pg.pos() and ph.pos() and (pg - ph).pos() and da.pos() and db.pos() and dc.pos()
        and (j[1] - dc).pos() and (k[1] - db).pos() and (j[1] - da).pos()
        and (k[3] - j[3]).nn() and (i[3] - k[3]).nn()
        and (((((j[3] * j[3]) * i[1]) * j[1]) * k[1]) * e - pg).pos() and split.nn()
        and (((((k[3] * i[1]) * j[1]) * e) - ((pg * k[3]) / ((j[3] * j[3]) * k[1]))) - (B2 * sec)).nn()
        and ((M * j[2]) - (B2 * ((ph / j[3]) - (db * sec)))).nn()
        and ((((L0 * j[1]) * k[1]) * (i[3] * i[3])) - pg).nn()
        and ((((L1 * i[1]) * k[1]) * (j[3] * j[3])) - ph).nn()
        and ((((L2 * i[1]) * j[1]) * (k[3] * k[3])) - pg).nn()
    )

def b_guard_exact(e, i, j, k, u, w, C):
    gr = b_ground(e, k, u)
    lower = (B2 * k[0]) - (u[4] / k[0])
    fe = b_fence(e, i, j, u, w)
    sl = b_slope(e, i, j, k, u, w)
    de = b_debt(e, i, u)
    if u[5]:
        bnd = (((i[1] + j[1]) * ((gr / B2) - w[0])) - ((B2 * u[1]) * j[0])).nn() and ((sl * w[0]) - de).nn()
    else:
        bnd = u[1].nn() and (B0 - u[1]).nn() and u[2].nn() and (B0 - u[2]).nn() and (((i[1] + j[1]) * w[0]) - ((B2 * u[0]) * i[0])).nn()
    return (
        bnd and u[0].nn() and u[1].nn() and (j[1] - u[0]).pos() and (i[1] - u[1]).pos()
        and (i[1] - e).nn() and u[3].nn() and C.pos()
        and ((C * ((j[1] - u[0]) * i[0])) - (((i[1] * j[1]) * e) + u[2])).nn()
        and ((C * ((i[1] - u[1]) * j[0])) - (((i[1] * j[1]) * e) + u[2])).nn()  # Trial.lean line 141: j.s!
        and ((i[1] * j[1]) - ((i[1].bmax(j[1]) * C) + (u[0] * (i[1] - e)))).pos()
        and w[4].nn() and lower.pos() and (((B1 / k[1]) - (B1 / lower)) - w[4]).nn()
        and gr.pos() and w[0].pos() and w[1].pos() and w[2].nn() and w[3].nn()
        and (fe - (j[1] * (C - gr))).pos() and ((fe * w[1]) - de).nn()
        and (sl - (fe * w[2])).nn() and (u[3] - (fe * w[3])).nn()
    )

def b_screen(D, S, c, H, b, E, v, w):
    base = (((B3 * c) * D[0]) - ((c * c) * c)) - ((H * w[1]) * (S[0] * S[0]))
    rest = (H * (v - (w[4] * E))) * (S[0] + b_trend_eval(S, w[1] - v, E, b))
    three = B3 * c
    gain = ((H * (S[0] * S[0])) + (rest * S[1])) - (three * D[1])
    eCoef = (((three * D[2]) + (w[3] * gain)) + ((H * w[4]) * (S[0] * S[0]))) - (rest * S[2])
    bCoef = ((three * D[3]) + (w[2] * gain)) - (rest * S[3])
    return gain.nn() and ((base + (eCoef * E)) + (bCoef * b)).pos()

def j_sides(p, x, y, z):
    return Jet.sub(p, Jet.const(B1), Jet.div(p, Jet.mul(p, y, z), Jet.mul(p, Jet.add(p, x, y), Jet.add(p, x, z))))

def j_measures(p, a, b, c, x, y):
    c1, c2 = Jet.const(B1), Jet.const(B2)
    sp = j_sides(p, x, y, c1); sq = j_sides(p, y, c1, x); sr = j_sides(p, c1, x, y)
    e = Jet.sub(p, Jet.add(p, Jet.add(p, sp, sq), sr), c2)
    d = Jet.sub(p, Jet.mul(p, c2, sp), e); f = Jet.sub(p, Jet.mul(p, c2, sq), e); t = Jet.sub(p, Jet.mul(p, c2, sr), e)
    N = Jet.add(p, Jet.add(p, Jet.mul(p, a, d), Jet.mul(p, b, f)), Jet.mul(p, c, t))
    M = Jet.div(p, Jet.add(p, Jet.add(p, a, b), c), c2)
    li = (sp, d, Jet.div(p, Jet.mul(p, a, d), N), Jet.div(p, Jet.sub(p, M, a), N))
    lj = (sq, f, Jet.div(p, Jet.mul(p, b, f), N), Jet.div(p, Jet.sub(p, M, b), N))
    lk = (sr, t, Jet.div(p, Jet.mul(p, c, t), N), Jet.div(p, Jet.sub(p, M, c), N))
    return e, li, lj, lk

def j_spine(p, e, i, j, k):
    jk = Jet.add(p, j[1], k[1])
    return Jet.sub(p, Jet.mul(p, i[0], i[0]), Jet.div(p, Jet.mul(p, Jet.mul(p, e, i[1]), Jet.mul(p, jk, jk)), Jet.mul(p, Jet.mul(p, Jet.const(B4), j[1]), k[1])))

def j_norm(p, e, i, j, k):
    sp, sq, sr = j_spine(p, e, i, j, k), j_spine(p, e, j, k, i), j_spine(p, e, k, i, j)
    return Jet.add(p, Jet.add(p, Jet.add(p, Jet.mul(p, Jet.mul(p, j[2], j[2]), sr), Jet.mul(p, Jet.mul(p, k[2], k[2]), sq)), Jet.mul(p, Jet.mul(p, j[2], k[2]), Jet.sub(p, Jet.add(p, sq, sr), sp))), Jet.div(p, Jet.mul(p, Jet.mul(p, e, j[1]), k[1]), Jet.mul(p, Jet.const(B4), i[1])))

def j_groundR(p, e, i, j, k): return (j_norm(p, e, i, j, k), j_norm(p, e, j, k, i), j_norm(p, e, k, i, j))

def j_groundA(p, e, P, i, j, k, r):
    c2 = Jet.const(B2); s = Jet.sub(p, Jet.sub(p, i[0], e), P)
    return (Jet.div(p, Jet.sub(p, Jet.add(p, r[1], r[2]), Jet.mul(p, s, s)), c2), Jet.div(p, Jet.sub(p, Jet.add(p, r[2], r[0]), Jet.mul(p, j[0], j[0])), c2), Jet.div(p, Jet.sub(p, Jet.add(p, r[0], r[1]), Jet.mul(p, k[0], k[0])), c2))

def j_baseD(p, e, P, i, j, k, r, a):
    c2, c4 = Jet.const(B2), Jet.const(B4)
    sp, sq, sr = j_spine(p, e, i, j, k), j_spine(p, e, j, k, i), j_spine(p, e, k, i, j)
    diff = Jet.sub(p, Jet.add(p, sp, sq), sr)
    area = Jet.sub(p, Jet.mul(p, sp, sq), Jet.div(p, Jet.mul(p, diff, diff), c4))
    vol = Jet.mul(p, Jet.mul(p, Jet.mul(p, Jet.mul(p, Jet.mul(p, e, i[1]), j[1]), k[1]), Jet.mul(p, i[3], i[3])), area)
    gap = Jet.mul(p, Jet.sub(p, Jet.sub(p, i[0], e), Jet.div(p, P, c2)), P)
    cx = Jet.sub(p, Jet.mul(p, a[1], a[2]), Jet.mul(p, r[0], a[0]))
    return Jet.add(p, vol, Jet.mul(p, gap, Jet.add(p, Jet.mul(p, c2, cx), Jet.mul(p, r[0], gap))))

def b_slack(l, m, u, v, w, K, eps, i, j, k):
    A = K - ((l * j[0]) + (m * k[0]))
    W = (((u * u) / i[2]) + ((v * v) / j[2])) + ((w * w) / k[2])
    return (eps * ((B2 * A) + eps)) / W

def at_coord(a): return Box.point(a) / B_COORD

def lapprove(h, eps, cell, vals, stamps):
    """Exact mirror of Lean Boost.Chord.Mirror.approve (Cell.lean + Trial.lean + Mixture.lean)."""
    cL, cR, cU, cV = cell
    hor = at_coord(cL).hull(at_coord(cR))
    vert = at_coord(cU).hull(at_coord(cV))
    cx = (at_coord(cL) + at_coord(cR)) / B2
    cy = (at_coord(cU) + at_coord(cV)) / B2
    pad = Pad(hor - cx, vert - cy)
    xj = Jet(cx, B1, B0, hor)
    yj = Jet(cy, B0, B1, vert)
    e, i, j, k = j_measures(pad, Jet.const(Box.point(h[0])), Jet.const(Box.point(h[1])), Jet.const(Box.point(h[2])), xj, yj)
    g = b_slack(Box.point(h[3]), Box.point(h[4]), Box.point(h[5]), Box.point(h[6]), Box.point(h[7]), Box.point(h[8]), Box.point(eps), _jleg_val(i), _jleg_val(j), _jleg_val(k))
    p = tuple(Box.numbered(v) for v in vals)
    a, s, c = _jleg_val(i), _jleg_val(j), _jleg_val(k)
    def scan(ii, jj, kk, uu, st):
        w = tuple(Box.numbered(v) for v in st[:5])
        cap = Box.numbered(st[5])
        xyz = tuple(Box.numbered(v) for v in st[6:9])
        lc, lH = Box.numbered(st[9]), Box.numbered(st[10])
        if not (b_guard_exact(e.val, _jleg_val(ii), _jleg_val(jj), _jleg_val(kk), uu, w, cap) and b_shines(xyz, lc, lH)):
            return False
        bb = B0.hull(w[0]); EE = B0.hull(uu[4]); vv = B0.hull(w[1])
        y = lm_change(p[0], _jleg_val(ii), _jleg_val(jj), _jleg_val(kk))
        d = j_groundR(pad, e, ii, jj, kk)
        aa = j_groundA(pad, e, Jet.const(w[1]), ii, jj, kk, d)
        bright, dim = b_lights(xyz), b_sparks(xyz)
        dv, av = _jt_val(d), _jt_val(aa)
        sh = _bt_half(_bt_nbr(y))
        f, q = _bt_add(dv, _bt_half(y)), _bt_add(av, _bt_half(sh))
        r, m = _bt_add(dv, y), _bt_add(av, sh)
        iv, jv, kv = _jleg_val(ii), _jleg_val(jj), _jleg_val(kk)
        la = b_lam(iv[0], e.val, w[1], vv, EE, kv[1], bb)
        eta = jv[0] - (bb / B2)
        hh = b_turn(la, eta, kv[1], w[1], vv, EE, bb)
        D0 = j_baseD(pad, e, Jet.const(w[1]), ii, jj, kk, d, aa).val
        S0 = _jt_cofDot(pad, d, aa, _bt_jet(bright), _bt_jet(dim)).val
        D1 = lm_payment(_bt_gradD(f, q), p[0], iv, jv, kv)
        S1 = lm_payment(_bt_gradS(f, q, bright, dim), p[0], iv, jv, kv)
        D = b_trend(D0 + D1, la, eta, kv[1], _bt_moveD(r, m, hh))
        S = b_trend(S0 + S1, la, eta, kv[1], _bt_moveS(r, m, bright, dim, hh))
        return b_screen(D, S, lc, lH, bb, EE, vv, w)
    u0 = (p[2], B0, B0, B0, p[7], False)
    u2 = (p[4], B0, B0, B0, p[9], False)
    u1 = (p[3], B0, p[6], ((B2 * a[1]) * c[1]) * s[3] / s[2], p[8], True)
    u3 = (B0, p[3], p[6], ((B2 * a[1]) * c[1]) * s[3] / s[2], p[8], True)
    ok = (
        (p[0] - g).nn() and b_fit(e.val, a, s, c, p)
        and scan(k, j, i, u0, stamps[0])
        and scan(i, j, k, u2, stamps[1])
        and scan(i, k, j, u1, stamps[2])
        and scan(k, i, j, u3, stamps[3])
    )
    return ok, g


# Dense 2-var Poly2 matching Expand.lean slice = 1
class Poly2:
    __slots__ = ("c",)

    def __init__(self, c: List[List[int]]):
        self.c = c

    @staticmethod
    def const(k: int) -> "Poly2":
        return Poly2([[k]]) if k else Poly2([])

    @staticmethod
    def var_t() -> "Poly2":
        return Poly2([[], [1]])

    @staticmethod
    def var_u() -> "Poly2":
        return Poly2([[0, 1]])

    def scale(self, k: int) -> "Poly2":
        if k == 0 or not self.c:
            return Poly2([])
        return Poly2([[a * k for a in row] for row in self.c])

    def __add__(self, o: "Poly2") -> "Poly2":
        a, b = self.c, o.c
        n = max(len(a), len(b))
        out = []
        for i in range(n):
            ra = a[i] if i < len(a) else []
            rb = b[i] if i < len(b) else []
            m = max(len(ra), len(rb))
            out.append([(ra[j] if j < len(ra) else 0) + (rb[j] if j < len(rb) else 0) for j in range(m)])
        return Poly2(out)

    def __sub__(self, o: "Poly2") -> "Poly2":
        a, b = self.c, o.c
        n = max(len(a), len(b))
        out = []
        for i in range(n):
            ra = a[i] if i < len(a) else []
            rb = b[i] if i < len(b) else []
            m = max(len(ra), len(rb))
            out.append([(ra[j] if j < len(ra) else 0) - (rb[j] if j < len(rb) else 0) for j in range(m)])
        return Poly2(out)

    def __mul__(self, o: "Poly2") -> "Poly2":
        a, b = self.c, o.c
        if not a or not b:
            return Poly2([])
        out = [[] for _ in range(len(a) + len(b) - 1)]
        for i, ra in enumerate(a):
            if not ra:
                continue
            for j, rb in enumerate(b):
                if not rb:
                    continue
                row = out[i + j]
                need = len(ra) + len(rb) - 1
                if len(row) < need:
                    row.extend([0] * (need - len(row)))
                for p, x in enumerate(ra):
                    if x:
                        for q, y in enumerate(rb):
                            if y:
                                row[p + q] += x * y
        return Poly2(out)

    def sq(self) -> "Poly2":
        return self * self

    def all_nonneg(self) -> bool:
        return all(x >= 0 for row in self.c for x in row)


def poly_ex2(h, eps, x, y, z):
    ha, hb, hc, hl, hm, hu, hv, hw, hK = h
    w = x + y + z
    yz, xz, xy = y + z, x + z, x + y
    d = yz * xz * xy
    a, b, c = w * yz - y * z, w * xz - x * z, w * xy - x * y
    i, j, k = (x * a).scale(2), (y * b).scale(2), (z * c).scale(2)
    m = i.scale(ha) + j.scale(hb) + k.scale(hc)
    r = a * b * c
    g = d.scale(hK + eps) - (w * y * xz).scale(hl) - (w * z * xy).scale(hm)
    L = (j * k).scale(hu * hu * hb * hc) + (k * i).scale(hv * hv * hc * ha) + (i * j).scale(hw * hw * ha * hb)
    w2 = w.sq()
    tri = (ha + hb + hc) ** 2 - 2 * (ha * ha + hb * hb + hc * hc)
    Q = (
        (b * c * w2 * x * yz.sq()).scale(hb * hc)
        + (c * a * w2 * y * xz.sq()).scale(hc * ha)
        + (a * b * w2 * z * xy.sq()).scale(ha * hb)
    ).scale(2) - (r * x * y * z).scale(2 * tri)
    return (m * r * g.sq()).scale(4 * ha * hb * hc) - L * Q


def gain_ex2(h, x, y, z):
    ha, hb, hc, _, _, hu, hv, hw, _ = h
    w = x + y + z
    yz, xz, xy = y + z, x + z, x + y
    d = yz * xz * xy
    a, b, c = w * yz - y * z, w * xz - x * z, w * xy - x * y
    i, j, k = (x * a).scale(2), (y * b).scale(2), (z * c).scale(2)
    m = i.scale(ha) + j.scale(hb) + k.scale(hc)
    L = (j * k).scale(hu * hu * hb * hc) + (k * i).scale(hv * hv * hc * ha) + (i * j).scale(hw * hw * ha * hb)
    return m.sq() * d.sq() * L


def check_cone_of(h, eps, o, a, b) -> bool:
    t, u = Poly2.var_t(), Poly2.var_u()
    x = Poly2.const(o[0]) + t.scale(a[0]) + u.scale(b[0])
    y = Poly2.const(o[1]) + t.scale(a[1]) + u.scale(b[1])
    z = Poly2.const(o[2]) + t.scale(a[2]) + u.scale(b[2])
    return poly_ex2(h, eps, x, y, z).all_nonneg()


def check_road_of(h, origin, fit, a, b, c, d) -> bool:
    t, u = Poly2.var_t(), Poly2.var_u()
    N = Poly2.const(1) + t + u
    A = t.scale(a) + u.scale(c)
    B = t.scale(b) + u.scale(d)
    x = N.scale(origin[0]) + A
    y = N.scale(origin[1]) + B
    z = N.scale(SCALE_B)
    fb, fX, fY, fXX, fXY, fYY = fit
    lhs = (x * y * z).scale(2) * poly_ex2(h, 0, x, y, z) * z.sq().scale(SCALE_B)
    form = z.sq().scale(fb) + A * (z.scale(fX) + A.scale(fXX) + B.scale(fXY)) + B * (z.scale(fY) + B.scale(fYY))
    return (lhs + gain_ex2(h, x, y, z) * form).all_nonneg()


# ==============================================================================
# 4. Formatting & File Writers
# ==============================================================================

def fmt_int(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


def fmt_list(xs: Sequence[int]) -> str:
    return "[" + ",".join(str(x) for x in xs) + "]"


def write_phase_table(path: Path, def_name: str, enc_map: Dict[int, List[List[int]]], ks: Sequence[int], thm_prefix: str) -> None:
    def branch(idx: int) -> str:
        parts = []
        for k in ks:
            parts.append(f"if k={k} then {fmt_list(enc_map[k][idx])}")
        return " else ".join(parts) + " else [0]"

    L_str = str(PHASE_L)
    R_str = str(PHASE_R)
    lines = [
        "/- OPT_12 two-sided 5-parameter tilt table for 3SUM (Z) < 1.81898960540. -/",
        "/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/",
        "import Submission.Phase.Check",
        "",
        "namespace Boost.Phase.Bills",
        "",
        "set_option maxHeartbeats 4000000",
        "set_option maxRecDepth 10000",
        "",
        f"def {def_name} : Table :=",
        f"  ⟨(fun k j => ({branch(0)})[j]?.getD 0),",
        f"   (fun k j => ({branch(1)})[j]?.getD 0),",
        f"   (fun k j => ({branch(2)})[j]?.getD 0),",
        f"   (fun k j => ({branch(3)})[j]?.getD 0)⟩",
        "",
    ]
    for k in ks:
        lines.append(f"theorem {thm_prefix}{k} : Encodes {def_name}.code {L_str} {R_str} {k} :=")
        lines.append("  Table.correct _ _ _ _ (by decide +kernel) (by decide +kernel)")
        lines.append("")
    lines.append("end Boost.Phase.Bills")
    path.write_text("\n".join(lines) + "\n")


def write_bills(path: Path, tb: Dict[str, object]) -> None:
    U_left = tb["U_left"]
    U_right = tb["U_right"]
    V_lock = tb["V_lock"]
    cap = tb["cap"]
    top = tb["top"]
    lim = tb["lim"]
    drop = tb["drop"]
    gain = tb["gain"]
    p0, p1, p2, p3 = P0_NUMS_408
    text = f"""/- OPT_12 two-sided 5-parameter tilt bills for 3SUM (Z) < 1.81898960540. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Modified for the two-sided tilt and the 1.818989614 bound. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.Lefttable
import Submission.Phase.Righttable
import Submission.Phase.Pairtable
import Submission.Phase.Invariant

noncomputable section
namespace Boost.Phase.Bills
open Shell Turn.Tilt

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def income (n : ℕ) : Income ({F_ROW_408}*n) ({G_S_408}*n) ({W0_408}*n) :=
  ⟨leftTable.code, rightTable.code, pairTable.code, {PHASE_L}, {PHASE_R},
    {U_left}*n, {U_right}*n, {V_lock}*n,
    {cap}*n, {top}*n,
    {lim}*n, {drop}*n, {gain}*n⟩

variable {{n : ℕ}} (s : Form n)

private def total (f : Fin 4 → ℚ) := {p0} * f 0 + ({p1} * f 1 +
  ({p2} * f 2 + {p3} * f 3))

private theorem sum (f : Fin 4 → ℚ) (s : Form n) :
    (∑ i, f (flag s.1 i)) = total f * n := by
  rw [split_sum s.1 f]
  simp only [total, nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

private def src : Fin 4 → ℕ := ![1,2,3,4]
private def row (j : Fin 4) := 7 - src j

private theorem below (f : Fin 4 → ℚ) (v : ℕ)
    (ok : ((v*{PHASE_L}+2*{W0_408}:ℕ):ℚ) ≤ total f) (s : Form n) :
    ((v*n*{PHASE_L}+2*({W0_408}*n):ℕ):ℚ) ≤ ∑ i, f (flag s.1 i) := by
  rw [sum f s,mul_right_comm v,← mul_assoc 2,← add_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right ok (by positivity)

private theorem above (f : Fin 4 → ℚ) (v : ℕ)
    (ok : total f + {W0_408} ≤ v) (s : Form n) :
    (∑ i, f (flag s.1 i)) + (({W0_408}*n:ℕ):ℚ) ≤ ((v*n:ℕ):ℚ) := by
  rw [sum f s,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,← add_mul]
  exact mul_le_mul_of_nonneg_right ok (by positivity)

theorem fits (hc : Valid) : Fits (income n) (rowIdx hc s) (srcIdx hc s) := by
  have hx (i) : size (rowIdx hc s) i = row (flag s.1 i) := rowIdx_size hc s i
  have hy (i) : size (srcIdx hc s) i = src (flag s.1 i) := srcIdx_size hc s i
  refine ⟨rowIdx_surj hc s,srcIdx_surj hc s,?_,?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i; rw [hx]; exact (show ∀ j, row j ≤ 6 by decide) _
  · intro i; rw [hy]; exact (show ∀ j, src j ≤ 6 by decide) _
  · intro i; rw [hx,hy]; exact (show ∀ j, row j + src j = 7 by decide) _
  · intro i; rw [hx]; generalize flag s.1 i = j; fin_cases j
    · exact leftTable6
    · exact leftTable5
    · exact leftTable4
    · exact leftTable3
  · simp only [hx]
    exact below (fun j => mean leftTable.code.law leftTable.code.bits (row j))
      {U_left} (by decide +kernel) s
  · simp only [hx]
    exact below (fun j => mean leftTable.code.law leftTable.code.cnt (row j))
      {V_lock} (by decide +kernel) s
  · simp only [hx]
    exact above (fun j => mean leftTable.code.law leftTable.code.bits (row j))
      {cap} (by decide +kernel) s
  · intro i; rw [hy]; generalize flag s.1 i = j; fin_cases j
    · exact rightTable1
    · exact rightTable2
    · exact rightTable3
    · exact rightTable4
  · simp only [hy]
    exact below (fun j => mean rightTable.code.law rightTable.code.bits (src j))
      {U_right} (by decide +kernel) s
  · simp only [hy]
    exact below (fun j => mean rightTable.code.law rightTable.code.cnt (src j))
      {V_lock} (by decide +kernel) s
  · simp only [hy]
    exact above (fun j => mean rightTable.code.law rightTable.code.bits (src j))
      {top} (by decide +kernel) s
  · simp only [hx,hy]
    exact above (fun j => joint leftTable.code.law rightTable.code.law
        (fun _ _ i l => pairTable.code.bits 7 (i+l)) (row j) (src j))
      {lim} (by decide +kernel) s

theorem rich {{p a b c : ℕ}} (hn : 2^({PHASE_K}+20)*({PHASE_R}+1)^2 ≤ {W0_408}*n)
    (hx : Space p ({W0_408}*n) a b {PHASE_K} n ({U_left}*n) ({V_lock}*n) 0)
    (hy : Space p ({W0_408}*n) a c {PHASE_K} n ({U_right}*n) ({V_lock}*n) ({F_ROW_408}*n)) :
    Rich (income n) p a b c {PHASE_K} n := by
  refine ⟨Nat.succ_pos _,hn,?_,?_,pairTable7,?_,?_,hx,hy⟩
  · exact Nat.mul_le_mul_right _ (by decide)
  · rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
  · simp only [income]
    rw [mul_right_comm 6,← add_mul,← Nat.sub_mul,mul_right_comm _ n]
    exact Nat.mul_le_mul_right _ (by decide)
  · simp only [income]
    rw [mul_right_comm 12,← add_mul,← mul_assoc 7,← Nat.sub_mul,mul_right_comm _ n]
    exact Nat.mul_le_mul_right _ (by decide)

end Boost.Phase.Bills

#print axioms Boost.Phase.Bills.fits
#print axioms Boost.Phase.Bills.rich
"""
    path.write_text(text)


def write_dimension(path: Path, dims: Tuple[int, ...]) -> None:
    ds = ",".join(str(x) for x in dims)
    text = f"""/- OPT_12 direct rates for 3SUM (Z) < 1.81898960540. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Rings

namespace Boost.Chord.Mirror

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

def dims : Rates := ⟨{ds}⟩
def originRay : Ray := ⟨100455442,12816080,100000000⟩

theorem dims_sound : Sound dims := by
  constructor <;> decide

end Boost.Chord.Mirror
"""
    path.write_text(text)


def update_highways(dims: Tuple[int, ...]) -> None:
    ds = ",".join(str(x) for x in dims)
    pat = re.compile(r"(theorem highway\d+ : road )⟨[\d,]+⟩")
    for idx in (0, 1, 2, 3, 6, 7):
        src_text = (REF / f"Submission/Chord/Highway{idx}.lean").read_text()
        m = re.search(
            r"road ⟨[\d,]+⟩ ⟨(\d+),(\d+)⟩ ⟨([-\d,]+)⟩ (\(?[-\d]+\)?) (\(?[-\d]+\)?) (\(?[-\d]+\)?) (\(?[-\d]+\)?)",
            src_text,
        )
        assert m, f"Could not parse Highway{idx}.lean"
        ox, oy = int(m.group(1)), int(m.group(2))
        fit = tuple(int(v) for v in m.group(3).split(","))
        a, b, c, d = [int(m.group(k).strip("()")) for k in (4, 5, 6, 7)]
        assert (ox, oy) == ANCHOR and fit == LOWFIT
        assert check_road_of(dims, ANCHOR, LOWFIT, a, b, c, d), f"Highway{idx} FAILED road_of!"
        new_text, cnt = pat.subn(rf"\1⟨{ds}⟩", src_text)
        assert cnt == 1
        (DST / f"Submission/Chord/Highway{idx}.lean").write_text(new_text)
    print("[HIGHWAYS] 6/6 original highways (0,1,2,3,6,7) PASS exact Expand.road_of!")


def build_and_write_bl2x2(dims: Tuple[int, ...]) -> Dict[str, object]:
    """Partition BL quadrant [BOX_L*10^118, anchor.a] x [BOX_U*10^118, anchor.b] into 2x2 boxes."""
    xLo = BOX_L * (SCALE_B // COORD_DEN)
    xHi = ANCHOR[0]
    yLo = BOX_U * (SCALE_B // COORD_DEN)
    yHi = ANCHOR[1]
    xMid = (xLo + xHi) // 2
    yMid = (yLo + yHi) // 2
    sub_bounds = [
        (xLo, xMid, yLo, yMid),
        (xMid, xHi, yLo, yMid),
        (xLo, xMid, yMid, yHi),
        (xMid, xHi, yMid, yHi),
    ]
    fb, fX, fY, fXX, fXY, fYY = LOWFIT
    S = SCALE_B
    boxes = []
    for k, (lx, rx, ly, ry) in enumerate(sub_bounds):
        cx = (lx + rx) // 2
        cy = (ly + ry) // 2
        hx = max(cx - lx, rx - cx) + 1
        hy = max(cy - ly, ry - cy) + 1
        assert 0 < hx <= S and 0 < hy <= S
        assert cx - lx <= hx and rx - cx <= hx and cy - ly <= hy and ry - cy <= hy
        da = cx - ANCHOR[0]
        db = cy - ANCHOR[1]
        # Round linear shift coefficients to nearest integer
        dX_num = 2 * da * fXX + db * fXY
        dY_num = da * fXY + 2 * db * fYY
        nX = fX + (dX_num + S // 2) // S
        nY = fY + (dY_num + S // 2) // S
        dB_num = S * (da * fX + db * fY) + da * da * fXX + da * db * fXY + db * db * fYY
        nB = fB_val = fb + (dB_num // (S * S)) - 10
        sub_fit = (nB, nX, nY, fXX, fXY, fYY)
        # Verify exact fit_shift_le integer inequality: S*|I1| + S*|I2| <= I0
        I0 = S * S * (fb - nB) + S * (da * fX + db * fY) + (da * da * fXX + da * db * fXY + db * db * fYY)
        I1 = S * (fX - nX) + (2 * da * fXX + db * fXY)
        I2 = S * (fY - nY) + (da * fXY + 2 * db * fYY)
        assert S * abs(I1) + S * abs(I2) <= I0, f"BL{k} fit_shift_le failed: I0={I0}, rhs={S*abs(I1)+S*abs(I2)}"
        # Verify all 8 roads!
        roads = [
            (hx, 0, hx, hy),
            (hx, hy, 0, hy),
            (0, hy, -hx, hy),
            (-hx, hy, -hx, 0),
            (-hx, 0, -hx, -hy),
            (-hx, -hy, 0, -hy),
            (0, -hy, hx, -hy),
            (hx, -hy, hx, 0),
        ]
        for r_idx, (a, b, c, d) in enumerate(roads):
            assert check_road_of(dims, (cx, cy), sub_fit, a, b, c, d), f"BL{k} r{r_idx} FAILED road_of!"
        boxes.append(dict(k=k, cx=cx, cy=cy, hx=hx, hy=hy, sub_fit=sub_fit, roads=roads))
    print("[BL2x2] 4/4 sub-boxes, 32/32 roads + 4/4 fit_shift_le PASS exact checks!")
    return dict(xLo=xLo, xHi=xHi, yLo=yLo, yHi=yHi, xMid=xMid, yMid=yMid, boxes=boxes)


def write_bl2x2_files(dims: Tuple[int, ...], bl: Dict[str, object]) -> None:
    ds = ",".join(str(x) for x in dims)
    for bx in bl["boxes"]:
        k = bx["k"]
        cx, cy, hx, hy = bx["cx"], bx["cy"], bx["hx"], bx["hy"]
        sf = ",".join(fmt_int(v) if v < 0 else str(v) for v in bx["sub_fit"])
        lines = [
            f"/- OPT_12 BL quadrant sub-box {k} (8 roads) for 3SUM (Z) < 1.81898960540. -/",
            "/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/",
            "import Submission.Chord.Guardrail",
            "import Submission.Chord.Expand",
            "",
            "namespace Boost.Chord.Mirror",
            "",
            "set_option maxRecDepth 50000",
            "set_option maxHeartbeats 50000000",
            "set_option exponentiation.threshold 10000",
            "",
            f"def subOrigin{k} : Origin := ⟨{cx},{cy}⟩",
            f"def subFit{k} : FitData := ⟨{sf}⟩",
            "",
        ]
        for r_idx, (a, b, c, d) in enumerate(bx["roads"]):
            lines.append(
                f"theorem bl{k}_r{r_idx} : road ⟨{ds}⟩ subOrigin{k} subFit{k} {fmt_int(a)} {fmt_int(b)} {fmt_int(c)} {fmt_int(d)} :="
            )
            lines.append("  Expand.road_of (by decide +kernel)")
            lines.append("")
        lines.append("end Boost.Chord.Mirror")
        (DST / f"Submission/Chord/HighwayBL{k}.lean").write_text("\n".join(lines) + "\n")


def write_park(path: Path) -> None:
    text = """/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- Extended with park_three_quads, abs_sub_units_le_of_bounds, and fit_shift_le for OPT_12 BL2x2. -/
import Submission.Chord.Guardrail

namespace Boost.Chord.Mirror

namespace ParkProof

private theorem scale_pos : 0 < (scale : ℝ) := Int.cast_pos.mpr (by decide)

private def triangle (P : ℝ → ℝ → Prop) (a b c d : ℤ) :=
  ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → t + u ≤ 1 → P (a*t + c*u) (b*t + d*u)

private theorem flip {P : ℝ → ℝ → Prop} {a b c d : ℤ} (r : triangle P a b c d) :
    triangle P c d a b := by
  intro t u ht hu htu
  rw [add_comm ((c : ℝ)*t), add_comm ((d : ℝ)*t)]
  exact r u t hu ht (by rwa [add_comm])

private theorem quadrant {P : ℝ → ℝ → Prop} {a b : ℤ}
    (r : triangle P a 0 a b) (s : triangle P 0 b a b)
    {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    P (a*p) (b*q) := by
  rcases le_total q p with h | h
  · have hr := r (p-q) q (sub_nonneg.mpr h) hq (by rwa [sub_add_cancel])
    simpa only [Int.cast_zero, zero_mul, zero_add, ← mul_add, sub_add_cancel] using hr
  · have hs := s (q-p) p (sub_nonneg.mpr h) hp (by rwa [sub_add_cancel])
    simpa only [Int.cast_zero, zero_mul, zero_add, ← mul_add, sub_add_cancel] using hs

private theorem normalize {a : ℤ} (ha : 0 < a) {x : ℝ} (hx : |x| ≤ signedUnits a) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ (x*scale = a*p ∨ x*scale = (-a : ℤ)*p) := by
  have ha' : 0 < (a : ℝ) := Int.cast_pos.mpr ha
  have h : |x*scale| ≤ (a : ℝ) := by
    rw [abs_mul, abs_of_pos scale_pos]
    exact (le_div_iff₀ scale_pos).mp hx
  refine ⟨|x*scale| / (a : ℝ), div_nonneg (abs_nonneg _) ha'.le,
    (div_le_one ha').mpr h, ?_⟩
  rw [Int.cast_neg, neg_mul, mul_div_cancel₀ _ ha'.ne']
  rcases le_total 0 (x*scale) with hp | hn
  · exact Or.inl (abs_of_nonneg hp).symm
  · right; rw [abs_of_nonpos hn, neg_neg]

private theorem normalize_nonneg {a : ℤ} (ha : 0 < a) {x : ℝ} (hx0 : 0 ≤ x) (hx : |x| ≤ signedUnits a) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ x*scale = a*p := by
  have ha' : 0 < (a : ℝ) := Int.cast_pos.mpr ha
  have hxs : 0 ≤ x*scale := mul_nonneg hx0 scale_pos.le
  have h : x*scale ≤ (a : ℝ) := by
    rw [abs_of_nonneg hx0] at hx
    exact (le_div_iff₀ scale_pos).mp hx
  exact ⟨x*scale / (a : ℝ), div_nonneg hxs ha'.le, (div_le_one ha').mpr h,
    (mul_div_cancel₀ _ ha'.ne').symm⟩

private def cert (h : Rates) (o : Origin) (v : FitData) (A B : ℝ) : Prop :=
  let x := (o.a : ℝ) + A
  let y := (o.b : ℝ) + B
  let z := (scale : ℝ)
  0 ≤ 2*x*y*z*poly h 0 x y z * (scale*z^2) + gain h x y z * v.form A B z

private theorem restrict {h : Rates} {o : Origin} {v : FitData} {a b c d : ℤ}
    (r : road h o v a b c d) : triangle (cert h o v) a b c d := by
  intro t u ht hu htu
  have hr := r (1-(t+u)) t u (sub_nonneg.mpr htu) ht hu
  simpa only [cert, show 1-(t+u)+t+u = 1 by ring, mul_one] using hr

private theorem form_eq (v : FitData) (x y : ℝ) :
    v.form (x*scale) (y*scale) scale = v.actual x y * (scale*(scale : ℝ)^2) := by
  have hz := scale_pos
  dsimp only [FitData.form, FitData.actual, signedUnits]
  field_simp

private theorem translate (a : ℕ) (x : ℝ) : (a : ℝ) + (x-units a)*scale = x*scale := by
  simp only [units, BoxValue, numbered, Int.cast_natCast, sub_mul,
    div_mul_cancel₀ _ scale_pos.ne', add_sub_cancel]

private theorem finish {h : Rates} {o : Origin} {v : FitData} (sound : Sound h)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : cert h o v ((x-units o.a)*scale) ((y-units o.b)*scale)) :
    savedBy h.l h.m h.u h.v h.w h.K (measures h.a h.b h.c x y) ≤
      v.actual (x-units o.a) (y-units o.b) := by
  have hz := scale_pos
  dsimp only [cert] at hc
  rw [translate, translate, form_eq, ← mul_assoc (gain _ _ _ _), ← add_mul] at hc
  have hpos : 0 < (scale : ℝ)*(scale : ℝ)^2 := by positivity
  have hr := radial sound (mul_pos hx hz) (mul_pos hy hz) hz
    (nonneg_of_mul_nonneg_left hc hpos)
  simpa only [mul_div_cancel_right₀ _ hz.ne'] using hr

end ParkProof

open ParkProof in
theorem park {h : Rates} {o : Origin} {v : FitData} {a b : ℤ}
    (sound : Sound h) (ha : 0 < a) (hb : 0 < b)
    (r0 : road h o v a 0 a b) (r1 : road h o v a b 0 b)
    (r2 : road h o v 0 b (-a) b) (r3 : road h o v (-a) b (-a) 0)
    (r4 : road h o v (-a) 0 (-a) (-b)) (r5 : road h o v (-a) (-b) 0 (-b))
    (r6 : road h o v 0 (-b) a (-b)) (r7 : road h o v a (-b) a 0) :
    ∀ x y : ℝ, 0 < x → 0 < y → |x-units o.a| ≤ signedUnits a →
      |y-units o.b| ≤ signedUnits b →
      savedBy h.l h.m h.u h.v h.w h.K (measures h.a h.b h.c x y) ≤
        v.actual (x-units o.a) (y-units o.b) := by
  intro x y hx hy hX hY
  apply finish sound hx hy
  obtain ⟨p,hp,hp',ep⟩ := normalize ha hX
  obtain ⟨q,hq,hq',eq⟩ := normalize hb hY
  rcases ep with ep | ep <;> rcases eq with eq | eq <;> rw [ep,eq]
  · exact quadrant (restrict r0) (flip (restrict r1)) hp hp' hq hq'
  · exact quadrant (flip (restrict r7)) (restrict r6) hp hp' hq hq'
  · exact quadrant (flip (restrict r3)) (restrict r2) hp hp' hq hq'
  · exact quadrant (restrict r4) (flip (restrict r5)) hp hp' hq hq'

open ParkProof in
theorem park_three_quads {h : Rates} {o : Origin} {v : FitData} {a b : ℤ}
    (sound : Sound h) (ha : 0 < a) (hb : 0 < b)
    (r0 : road h o v a 0 a b) (r1 : road h o v a b 0 b)
    (r2 : road h o v 0 b (-a) b) (r3 : road h o v (-a) b (-a) 0)
    (r6 : road h o v 0 (-b) a (-b)) (r7 : road h o v a (-b) a 0) :
    ∀ x y : ℝ, 0 < x → 0 < y → (units o.a ≤ x ∨ units o.b ≤ y) →
      |x-units o.a| ≤ signedUnits a → |y-units o.b| ≤ signedUnits b →
      savedBy h.l h.m h.u h.v h.w h.K (measures h.a h.b h.c x y) ≤
        v.actual (x-units o.a) (y-units o.b) := by
  intro x y hx hy h3 hX hY
  apply finish sound hx hy
  rcases h3 with hxa | hyb
  · obtain ⟨p,hp,hp',ep⟩ := normalize_nonneg ha (sub_nonneg.mpr hxa) hX
    obtain ⟨q,hq,hq',eq⟩ := normalize hb hY
    rcases eq with eq | eq <;> rw [ep,eq]
    · exact quadrant (restrict r0) (flip (restrict r1)) hp hp' hq hq'
    · exact quadrant (flip (restrict r7)) (restrict r6) hp hp' hq hq'
  · obtain ⟨p,hp,hp',ep⟩ := normalize ha hX
    obtain ⟨q,hq,hq',eq⟩ := normalize_nonneg hb (sub_nonneg.mpr hyb) hY
    rcases ep with ep | ep <;> rw [ep,eq]
    · exact quadrant (restrict r0) (flip (restrict r1)) hp hp' hq hq'
    · exact quadrant (flip (restrict r3)) (restrict r2) hp hp' hq hq'

theorem abs_sub_units_le_of_bounds {lo hi c h : ℕ} {X : ℝ}
    (hlo : units lo ≤ X) (hhi : X ≤ units hi)
    (h1 : (c : ℤ) - (lo : ℤ) ≤ (h : ℤ)) (h2 : (hi : ℤ) - (c : ℤ) ≤ (h : ℤ)) :
    |X - units c| ≤ signedUnits h := by
  have hs : 0 < (scale : ℝ) := ParkProof.scale_pos
  rw [abs_le]
  constructor
  · have h1r : ((c : ℝ) - (lo : ℝ)) ≤ (h : ℝ) := by exact_mod_cast h1
    have hdiv : ((lo : ℝ) - (c : ℝ)) / (scale : ℝ) ≥ -((h : ℝ) / (scale : ℝ)) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    simp only [units, BoxValue, numbered, signedUnits, Int.cast_natCast] at hlo ⊢
    rw [sub_div] at hdiv
    linarith
  · have h2r : ((hi : ℝ) - (c : ℝ)) ≤ (h : ℝ) := by exact_mod_cast h2
    have hdiv : ((hi : ℝ) - (c : ℝ)) / (scale : ℝ) ≤ (h : ℝ) / (scale : ℝ) :=
      div_le_div_of_nonneg_right h2r hs.le
    simp only [units, BoxValue, numbered, signedUnits, Int.cast_natCast] at hhi ⊢
    rw [sub_div] at hdiv
    linarith

theorem signedUnits_le_one {a : ℤ} (ha : a ≤ scale) : signedUnits a ≤ 1 :=
  (div_le_one ParkProof.scale_pos).mpr (Int.cast_le.mpr ha)

theorem fit_shift_le {o o' : Origin} {v v' : FitData} {x y : ℝ}
    (hxx : v'.XX = v.XX) (hxy : v'.XY = v.XY) (hyy : v'.YY = v.YY)
    (hx : |x - units o'.a| ≤ 1) (hy : |y - units o'.b| ≤ 1)
    (hcert :
      let da : ℤ := (o'.a : ℤ) - (o.a : ℤ)
      let db : ℤ := (o'.b : ℤ) - (o.b : ℤ)
      let S : ℤ := scale
      let I0 : ℤ := S^2 * (v.base - v'.base) + S * (da * v.X + db * v.Y) + (da^2 * v.XX + da * db * v.XY + db^2 * v.YY)
      let I1 : ℤ := S * (v.X - v'.X) + (2 * da * v.XX + db * v.XY)
      let I2 : ℤ := S * (v.Y - v'.Y) + (da * v.XY + 2 * db * v.YY)
      S * |I1| + S * |I2| ≤ I0) :
    v'.actual (x - units o'.a) (y - units o'.b) ≤ v.actual (x - units o.a) (y - units o.b) := by
  have hs : 0 < (scale : ℝ) := ParkProof.scale_pos
  have hs' : (scale : ℝ) ≠ 0 := ParkProof.scale_pos.ne'
  set u : ℝ := x - units o'.a
  set w : ℝ := y - units o'.b
  set da : ℤ := (o'.a : ℤ) - (o.a : ℤ)
  set db : ℤ := (o'.b : ℤ) - (o.b : ℤ)
  set S : ℤ := scale
  set I0 : ℤ := S^2 * (v.base - v'.base) + S * (da * v.X + db * v.Y) + (da^2 * v.XX + da * db * v.XY + db^2 * v.YY)
  set I1 : ℤ := S * (v.X - v'.X) + (2 * da * v.XX + db * v.XY)
  set I2 : ℤ := S * (v.Y - v'.Y) + (da * v.XY + 2 * db * v.YY)
  have hdx : x - units o.a = u + (da : ℝ) / (S : ℝ) := by
    simp only [u, da, S, units, BoxValue, numbered, Int.cast_sub, Int.cast_natCast]
    field_simp; ring
  have hdy : y - units o.b = w + (db : ℝ) / (S : ℝ) := by
    simp only [w, db, S, units, BoxValue, numbered, Int.cast_sub, Int.cast_natCast]
    field_simp; ring
  have hid : (S : ℝ)^3 * (v.actual (x - units o.a) (y - units o.b) - v'.actual u w) =
      (I0 : ℝ) + (S : ℝ) * (I1 : ℝ) * u + (S : ℝ) * (I2 : ℝ) * w := by
    rw [hdx, hdy]
    simp only [FitData.actual, signedUnits, hxx, hxy, hyy, I0, I1, I2, S]
    push_cast
    have hsc : (scale : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
    field_simp [hsc]; ring
  have hb1 : -((S : ℝ) * |(I1 : ℝ)|) ≤ (S : ℝ) * (I1 : ℝ) * u := by
    have ha : |(S : ℝ) * (I1 : ℝ) * u| ≤ (S : ℝ) * |(I1 : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_pos hs]
      exact mul_le_of_le_one_right (by positivity) hx
    exact (abs_le.mp ha).1
  have hb2 : -((S : ℝ) * |(I2 : ℝ)|) ≤ (S : ℝ) * (I2 : ℝ) * w := by
    have ha : |(S : ℝ) * (I2 : ℝ) * w| ≤ (S : ℝ) * |(I2 : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_pos hs]
      exact mul_le_of_le_one_right (by positivity) hy
    exact (abs_le.mp ha).1
  have hc' : (S : ℝ) * |(I1 : ℝ)| + (S : ℝ) * |(I2 : ℝ)| ≤ (I0 : ℝ) := by exact_mod_cast hcert
  have hdiff : 0 ≤ (S : ℝ)^3 * (v.actual (x - units o.a) (y - units o.b) - v'.actual u w) := by
    linarith only [hid, hb1, hb2, hc']
  have hnn : 0 ≤ v.actual (x - units o.a) (y - units o.b) - v'.actual u w :=
    nonneg_of_mul_nonneg_right hdiff (by positivity)
  linarith

end Boost.Chord.Mirror
"""
    path.write_text(text)


def write_round(path: Path, bl: Dict[str, object]) -> None:
    xLo, xMid, xHi = bl["xLo"], bl["xMid"], bl["xHi"]
    yLo, yMid, yHi = bl["yLo"], bl["yMid"], bl["yHi"]
    boxes = bl["boxes"]
    def case_block(k: int, lo_x: int, hi_x: int, lo_y: int, hi_y: int, x_lo_h: str, x_hi_h: str, y_lo_h: str, y_hi_h: str) -> str:
        hx = boxes[k]["hx"]
        hy = boxes[k]["hy"]
        return f"""        have hbx : |x/z - units subOrigin{k}.a| ≤ signedUnits {hx} :=
          abs_sub_units_le_of_bounds {x_lo_h} {x_hi_h} (by decide) (by decide)
        have hby : |y/z - units subOrigin{k}.b| ≤ signedUnits {hy} :=
          abs_sub_units_le_of_bounds {y_lo_h} {y_hi_h} (by decide) (by decide)
        have h1 := park (o := subOrigin{k}) (v := subFit{k}) (a := {hx}) (b := {hy})
          dims_sound (by decide) (by decide) bl{k}_r0 bl{k}_r1 bl{k}_r2 bl{k}_r3 bl{k}_r4 bl{k}_r5 bl{k}_r6 bl{k}_r7
          (x/z) (y/z) (div_pos hx hz) (div_pos hy hz) hbx hby
        have h2 := fit_shift_le (o := anchor) (o' := subOrigin{k}) (v := lowFit) (v' := subFit{k})
          rfl rfl rfl (hbx.trans (signedUnits_le_one (by decide)))
          (hby.trans (signedUnits_le_one (by decide)))
          (by decide +kernel)
        exact h1.trans h2"""

    text = f"""/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- OPT_12 BL2x2 partition for 3SUM (Z) < 1.81898960540. -/
import Submission.Chord.Pillar
import Submission.Chord.Park
import Submission.Chord.Highway0
import Submission.Chord.Highway1
import Submission.Chord.Highway2
import Submission.Chord.Highway3
import Submission.Chord.Highway6
import Submission.Chord.Highway7
import Submission.Chord.HighwayBL0
import Submission.Chord.HighwayBL1
import Submission.Chord.HighwayBL2
import Submission.Chord.HighwayBL3

namespace Boost.Chord.Mirror

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private theorem coord_eq_units (n : ℕ) : coord n = units (n * 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  simp only [coord, units, BoxValue, numbered, scale]
  push_cast
  ring

theorem round (ok : RangePaid dims anchor lowFit ⟨{BOX_L},{BOX_R},{BOX_U},{BOX_V}⟩) : Paid dims ⟨{BOX_L},{BOX_R},{BOX_U},{BOX_V}⟩ := by
  intro x y z hx hy hz hc
  right
  have cert : savedBy dims.l dims.m dims.u dims.v dims.w dims.K (measures dims.a dims.b dims.c (x/z) (y/z)) ≤
      lowFit.actual (x/z - units anchor.a) (y/z - units anchor.b) := by
    by_cases h3 : units anchor.a ≤ x/z ∨ units anchor.b ≤ y/z
    · have cmp : |x/z-units anchor.a| ≤ signedUnits {ORIG_HX} ∧ |y/z-units anchor.b| ≤ signedUnits {ORIG_HY} := by
        have hor : (hull (atCoord {BOX_L}) (atCoord {BOX_R})).mem (x/z) :=
          (coord_mem _).between (coord_mem _) hc.1 hc.2.1
        have vert : (hull (atCoord {BOX_U}) (atCoord {BOX_V})).mem (y/z) :=
          (coord_mem _).between (coord_mem _) hc.2.2.1 hc.2.2.2
        have m := hor.sub (units_mem anchor.a)
        have n := vert.sub (units_mem anchor.b)
        have ra := signedUnits_mem {ORIG_HX}
        have rb := signedUnits_mem {ORIG_HY}
        rw [abs_le,abs_le]
        exact ⟨⟨(neg_mem ra).le m (by decide +kernel),m.le ra (by decide +kernel)⟩,
          ⟨(neg_mem rb).le n (by decide +kernel),n.le rb (by decide +kernel)⟩⟩
      exact park_three_quads (o := anchor) (v := lowFit) (a := {ORIG_HX}) (b := {ORIG_HY})
        dims_sound (by decide) (by decide) highway0 highway1 highway2 highway3 highway6 highway7
        (x/z) (y/z) (div_pos hx hz) (div_pos hy hz) h3 cmp.1 cmp.2
    · push Not at h3
      have hxl : units {xLo} ≤ x/z := by
        have := hc.1; rwa [coord_eq_units] at this
      have hyl : units {yLo} ≤ y/z := by
        have := hc.2.2.1; rwa [coord_eq_units] at this
      have hxr : x/z ≤ units {xHi} := h3.1.le
      have hyr : y/z ≤ units {yHi} := h3.2.le
      rcases le_total (x/z) (units {xMid}) with hxM | hxM <;> rcases le_total (y/z) (units {yMid}) with hyM | hyM
      ·
{case_block(0, xLo, xMid, yLo, yMid, "hxl", "hxM", "hyl", "hyM")}
      ·
{case_block(2, xLo, xMid, yMid, yHi, "hxl", "hxM", "hyM", "hyr")}
      ·
{case_block(1, xMid, xHi, yLo, yMid, "hxM", "hxr", "hyl", "hyM")}
      ·
{case_block(3, xMid, xHi, yMid, yHi, "hxM", "hxr", "hyM", "hyr")}
  obtain ⟨p,hp,hr⟩ := ok _ _ hc
  exact ⟨p,cert.trans hp,hr⟩

end Boost.Chord.Mirror
"""
    path.write_text(text)


def update_nets(dims: Tuple[int, ...]) -> None:
    """For all 602 Net0..11 parts, bump ONLY t.g = max(old_g, g_box.r + 10^108) and verify 602/602."""
    pat = re.compile(
        r"(theorem (part\d+) : Covered dims (\d+) ⟨(\d+),(\d+),(\d+),(\d+)⟩ :=\s+leaf ⟨)([^,]+,[^,]+,[^,]+,[^,]+,[^,]+,[^,]+,[^,]+,[^,]+,[^,]+,[^,]+),⟨([^⟩]+)⟩,⟨([^⟩]+)⟩,⟨([^⟩]+)⟩,⟨([^⟩]+)⟩(⟩ \(by decide \+kernel\))"
    )
    total_parts = 0
    bumped_parts = 0
    max_bump = 0
    for idx in range(12):
        src_text = (REF / f"Submission/Chord/Net{idx}.lean").read_text()
        matches = list(pat.finditer(src_text))
        assert matches, f"No matches in Net{idx}.lean"
        out = []
        pos = 0
        for m in matches:
            total_parts += 1
            eps = int(m.group(3))
            cell = (int(m.group(4)), int(m.group(5)), int(m.group(6)), int(m.group(7)))
            vals = [int(v) for v in m.group(8).split(",")]
            stamps = [tuple(int(v) for v in m.group(g_i).split(",")) for g_i in (9, 10, 11, 12)]
            ok, g_box = lapprove(dims, eps, cell, vals, stamps)
            if not ok:
                new_g = max(vals[0], g_box.r + 10 ** 108)
                bump = new_g - vals[0]
                if bump > max_bump:
                    max_bump = bump
                vals[0] = new_g
                ok, g_box2 = lapprove(dims, eps, cell, vals, stamps)
                assert ok, f"Net{idx} {m.group(2)} FAILED even after bumping t.g (old_g={m.group(8).split(',')[0]}, g_box={g_box.l}..{g_box.r}, new_g={new_g})!"
                bumped_parts += 1
            out.append(src_text[pos:m.start()])
            out.append(m.group(1) + ",".join(str(v) for v in vals) + f",⟨{m.group(9)}⟩,⟨{m.group(10)}⟩,⟨{m.group(11)}⟩,⟨{m.group(12)}⟩" + m.group(13))
            pos = m.end()
        out.append(src_text[pos:])
        (DST / f"Submission/Chord/Net{idx}.lean").write_text("".join(out))
    assert total_parts == 602, f"Expected 602 parts, got {total_parts}"
    print(f"[NETS] {total_parts}/602 parts PASS exact Lean approve! (bumped t.g on {bumped_parts} parts, max bump = {max_bump/1e126:.3e})")


def verify_ray_beyond(dims: Tuple[int, ...]) -> None:
    pat = re.compile(
        r"cone dims (\d+) ⟨(\d+),(\d+),(\d+)⟩ ⟨(\d+),(\d+),(\d+)⟩ ⟨(\d+),(\d+),(\d+)⟩"
    )
    total = 0
    for idx in range(5):
        text = (REF / f"Submission/Chord/RayBeyond{idx}.lean").read_text()
        matches = list(pat.finditer(text))
        assert matches, f"No cones in RayBeyond{idx}.lean"
        for m in matches:
            total += 1
            eps = int(m.group(1))
            o = (int(m.group(2)), int(m.group(3)), int(m.group(4)))
            a = (int(m.group(5)), int(m.group(6)), int(m.group(7)))
            b = (int(m.group(8)), int(m.group(9)), int(m.group(10)))
            assert check_cone_of(dims, eps, o, a, b), f"RayBeyond{idx} cone #{total} FAILED!"
    assert total == 60, f"Expected 60 cones, got {total}"
    print(f"[RAYS] {total}/60 cones PASS unchanged with opt12Dims!")


def write_curve_files(dims: Tuple[int, ...], p: Dict[str, int]) -> None:
    d_l, d_m, d_u, d_v, d_w, d_K = dims[3:]
    hx_e, hy_e, ho_e, he_e, hi_e = p["hx_e"], p["hy_e"], p["ho_e"], p["he_e"], p["hi_e"]

    aim_text = f"""/- OPT_12 direct rates for 3SUM (Z) < 1.81898960540. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Curve.COP
import Submission.Curve.Extract
noncomputable section
open scoped Classical NNReal
namespace Boost.Curve
open OAI.LinearAlgebra.SpectralBooks
open SiteTensor

abbrev Character := normalizedSpectrum ((· ≤ ·) : TensorClass.{{0}} (Fin 3) ℚ → _ → Prop)

def Aim : Prop := ∀ (φ : Character)
    {{r : ℝ}} (hr : 0 ≤ r) (hr1 : r < 1),
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices ℚ X) (a b c o : X),
      (∀ T : Raw.{{0}} (Fin 3) ℚ, P.price T ![a,b,c] = rawLogPrice φ r T) ∧
      0*dist b c + {d_l}*dist c a + {d_m}*dist a b +
      ({d_u}*dist o a + {d_v}*dist o b + {d_w}*dist o c) ≤ {d_K}

end Boost.Curve
"""
    (DST / "Submission/Curve/Aim.lean").write_text(aim_text)

    rank_text = f"""/- OPT_12 direct rates for 3SUM (Z) < 1.81898960540. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Offset.DenseRank
import Submission.Curve.Aim
import Submission.OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
import Submission.Curve.Extract
import Submission.Band.Price
import Submission.Offset.AddRank

noncomputable section
namespace Boost.Curve
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open Fintype (card)
open Filter Topology Offset
open scoped NNReal Classical


private theorem log_card {{A : Type}} [Fintype A] [Nonempty A] {{N k : ℕ}} (h : card A ≤ N ^ k) :
    Real.logb 2 (card A) ≤ (k : ℝ) * Real.logb 2 N := by
  have h' : (card A : ℝ) ≤ (N : ℝ)^k := by exact_mod_cast h
  have H := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show (0:ℝ) < card A by exact_mod_cast Fintype.card_pos) h'
  rwa [Real.logb_pow] at H

variable {{X Y O E W V I : Type}} [Fintype I] [Nonempty I] [Fintype X] [Fintype Y] [Fintype O]
  [Fintype E] [Fintype W] [Fintype V] [Nonempty X] [Nonempty Y] [Nonempty O]
  [Nonempty E] [Nonempty W] [Nonempty V]

set_option maxHeartbeats 1600000 in
private theorem ribbon_bound (placed : Aim) {{N : ℕ}} (hN : 2 ≤ N) (D : X → Y → O → E → W → I → ℤ)
    (hx : card X ≤ N ^ {hy_e}) (hy : card Y ≤ N ^ {hx_e}) (ho : card O ≤ N ^ {ho_e})
    (he : card E ≤ N ^ {he_e}) (hw : card W ≤ N ^ 0) (hv : card V ≤ N ^ 0) (hi : card I ≤ N ^ {hi_e})
    (φ : Character) {{r : ℝ}} (hr : 0 ≤ r) (hr1 : r < 1) :
    rawLogPrice φ r (ofThree (fun x y z => (ribbon (V := V) D x y z : ℚ))) ≤
      {d_K} * Real.logb 2 N := by
  obtain ⟨Z,inst,P,a,b,c,p,prices,pay⟩ := placed φ hr hr1
  rw [← prices]
  have hn := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have ex := mul_le_mul_of_nonneg_right (log_card hx) (dist_nonneg (x := a) (y := p))
  have ey := mul_le_mul_of_nonneg_right (log_card hy) (dist_nonneg (x := c) (y := p))
  have eo := mul_le_mul_of_nonneg_right (log_card ho) (dist_nonneg (x := b) (y := p))
  have ee := mul_le_mul (log_card he) (P.diagonal_triangle_le_half_perimeter a c p)
    (P.diagonal_nonneg _) (by positivity)
  have ew := mul_le_mul (log_card hw) (P.diagonal_triangle_le_half_perimeter b c p)
    (P.diagonal_nonneg _) (by positivity)
  have ev := mul_le_mul_of_nonneg_right (log_card hv) (dist_nonneg (x := b) (y := c))
  have ei := mul_le_mul (log_card hi) (P.diagonal_triangle_le_half_perimeter a b p)
    (P.diagonal_nonneg _) (by positivity)
  have R := ribbon_price (V := V) D P a b c p
  norm_num only [Nat.cast_ofNat, Nat.cast_zero, dist_comm p a,dist_comm p b,dist_comm p c,dist_comm c a] at ex ey eo ee ew ev ei pay
  linarith only [ex,ey,eo,ee,ew,ev,ei,R,mul_le_mul_of_nonneg_right pay hn]

theorem ribbon_rank (placed : Aim) {{N t : ℕ}} (hN : 2 ≤ N) (b : N ^ {d_K} < t) (D : X → Y → O → E → W → I → ℤ)
    (hx : card X ≤ N ^ {hy_e}) (hy : card Y ≤ N ^ {hx_e}) (ho : card O ≤ N ^ {ho_e})
    (he : card E ≤ N ^ {he_e}) (hw : card W ≤ 1) (hv : card V ≤ 1) (hi : card I ≤ N ^ {hi_e}) :
    PowerCheap (ribbon (V := V) D) t := by
  apply extract
  intro φ
  let T := ofThree (fun x y z => (ribbon (V := V) D x y z : ℚ))
  have H : Real.logb 2 (φ.val (ofRaw T) : ℝ) ≤ {d_K} * Real.logb 2 N := by
    have lim : Tendsto (fun r : ℝ => r) (𝓝[<] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
    rw [← one_mul (Real.logb 2 (φ.val (ofRaw T) : ℝ))]
    apply le_of_tendsto (lim.mul_const _)
    filter_upwards [lim.eventually (le_mem_nhds (by norm_num : (0:ℝ)<1)),
      self_mem_nhdsWithin] with r hr hr1
    exact ribbon_bound placed hN D hx hy ho he hw hv hi φ hr hr1
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have lim : (φ.val (ofRaw T) : ℝ) ≤ (N:ℝ) ^ ({d_K}:ℕ) := by
    by_contra! h
    have e := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (by positivity) h
    rw [Real.logb_pow, Nat.cast_ofNat] at e
    exact e.not_ge H
  exact lim.trans_lt (by exact_mod_cast b)

theorem power_prod {{A B C A' B' C' : Type}} {{T : A → B → C → ℤ}} {{U : A' → B' → C' → ℤ}}
    {{r s : ℕ}} (h : PowerCheap T r) (g : Cheap U s) :
    PowerCheap (fun (x : A × A') (y : B × B') (z : C × C') => T x.1 y.1 z.1 * U x.2 y.2 z.2)
      (r*s) := by
  obtain ⟨k,hk,b⟩ := h
  refine ⟨k,hk,?_⟩
  rw [mul_pow]
  obtain ⟨L,hL,α,β,γ,H⟩ := b.prod (g.pow k)
  let pair {{I J : Type}} (x : Fin k → I × J) := (Prod.fst ∘ x,Prod.snd ∘ x)
  refine ⟨L,hL,fun i x => α i (pair x), fun i y => β i (pair y), fun z i => γ (pair z) i,?_⟩
  intro x y z
  simp only [H,Finset.prod_mul_distrib,pair,Function.comp_apply]

end Boost.Curve
"""
    (DST / "Submission/Curve/Rank.lean").write_text(rank_text)

    places_text = f"""/- OPT_12 direct Selection (ρ = 1, no Retune) for 3SUM (Z) < 1.81898960540. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Coupon
import Submission.Chord.Saved
import Submission.Chord.Placed
import Submission.Curve.COP
import Submission.Curve.Aim
import Submission.OAI.LinearAlgebra.SpectralBooks.GeodesicExtension
import Submission.OAI.LinearAlgebra.SpectralBooks.Curvature
import Submission.OAI.LinearAlgebra.SpectralBooks.Fermion.FermionExtract
import Submission.OAI.LinearAlgebra.SpectralBooks.Fermion.WickIdentity

noncomputable section
open scoped Classical NNReal
namespace Boost.Curve
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open SiteTensor

private theorem directSelect (coupon : Boost.Chord.Coupon Boost.Chord.Mirror.dims) :
    Boost.Chord.Selection Boost.Chord.Mirror.dims := by
  intro x y z hx hy hz
  refine ⟨Boost.Chord.Mirror.dims, fun _ _ _ => True, Boost.Chord.Mirror.dims_sound, ?_, trivial, coupon x y z hx hy hz⟩
  intro s t r S T R i j k sn tn rn hs ht hr hT hR cop hi hj hk pi pk ei ek _
  right
  refine ⟨1, zero_le_one, by simp, ?_⟩
  have hl := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) Boost.Chord.Mirror.dims.l)
  have hm := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) Boost.Chord.Mirror.dims.m)
  linarith

private theorem scaled (φ : Character) {{r : ℝ}} (hr : 0 ≤ r) (hr1 : r < 1) :
    let d := rawWireDistance φ r
    d 1 2 < 1 ∧ d 2 0 < 1 ∧ d 0 1 < 1 ∧
    ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      4 * (y*z*d 1 2 + z*x*d 2 0 + x*y*d 0 1) ≤ (x+y+z)^2 := by
  have e (s t : Fin 3) : rawWireDistance φ r s t = r * rawWireDistance φ 1 s t := by
    simp [rawWireDistance, rawLogPrice]
  have h (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      4 * (y*z*rawWireDistance φ r 1 2 + z*x*rawWireDistance φ r 2 0 + x*y*rawWireDistance φ r 0 1)
        ≤ r * (x+y+z)^2 := by
    rw [e,e 2,e 0]
    linarith only [mul_le_mul_of_nonneg_left (COP φ x y z hx hy hz) hr]
  refine ⟨?_,?_,?_,fun x y z hx hy hz => (h _ _ _ hx hy hz).trans (mul_le_of_le_one_left
    (sq_nonneg _) hr1.le)⟩
  · linarith only [h 0 1 1 le_rfl zero_le_one zero_le_one,hr1]
  · linarith only [h 1 0 1 zero_le_one le_rfl zero_le_one,hr1]
  · linarith only [h 1 1 0 zero_le_one zero_le_one le_rfl,hr1]

theorem placed (φ : Character)
    {{r : ℝ}} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices ℚ X) (a b c o : X),
      (∀ T : Raw.{{0}} (Fin 3) ℚ, P.price T ![a,b,c] = rawLogPrice φ r T) ∧
      0*dist b c + {d_l}*dist c a + {d_m}*dist a b +
      ({d_u}*dist o a + {d_v}*dist o b + {d_w}*dist o c) ≤ {d_K} := by
  obtain ⟨X,inst,P,p,complete,g,distp,hp⟩ :=
    SpectralPlacementPrices.realize_finite_point_geodesic φ r hr
  have paid (T : Raw.{{0}} (Fin 3) ℚ) : P.price T p = rawLogPrice φ r T := by
    have e := hp T id
    rw [Function.comp_id, rawLogPrice,ofRaw_eq_iff.mpr T.group_id_equivalent] at e
    exact e
  have dg := paid (Raw.diagonal (Fin 3) ℚ (Fin 2))
  have he := map_natCast (normalizedSpectrum.toRingHom φ) 2
  change φ.val (2 : TensorClass.{{0}} (Fin 3) ℚ) = 2 at he
  rw [P.price_binaryDiagonal_eq,rawLogPrice,ofRaw_diagonal_fin_eq_natCast] at dg
  have hdg : P.diagonal {{p 0,p 1,p 2}} = r := by
    simpa [show (Finset.univ : Finset (Fin 3)) = {{0,1,2}} by decide,he,
      Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using dg
  have hc := P.catZero_of_truncatedIdentity g
    (Fermion.truncatedIdentity_of_laurent Fermion.laurentCrossingIdentity)
  obtain ⟨h₀,h₁,h₂,cp⟩ := scaled φ hr hr1
  obtain ⟨o,ho⟩ := Boost.Chord.repriced Boost.Chord.saved (directSelect Boost.Chord.Mirror.coupon) P hc (p 0) (p 1) (p 2) (hdg.le.trans hr1.le)
    (by rw [distp]; exact h₀) (by rw [distp]; exact h₁) (by rw [distp]; exact h₂)
    (by simp_rw [distp]; exact cp)
  norm_num [Boost.Chord.Mirror.dims] at ho
  refine ⟨X,inst,P,p 0,p 1,p 2,o,?_,by simpa using ho⟩
  rw [show ![p 0,p 1,p 2] = p by funext i; fin_cases i <;> rfl]
  exact paid

end Boost.Curve
"""
    (DST / "Submission/Curve/Places.lean").write_text(places_text)


def replace_old_exponents(text: str, mapping: Sequence[Tuple[str, str]]) -> str:
    for old, new in mapping:
        assert old in text, f"Expected literal {old[:24]}... not found!"
        text = text.replace(old, new)
    return text


def write_gate_and_price(p: Dict[str, int]) -> None:
    # Read verbatim from REF and replace the 7 exact 92/93-digit exponent literals
    mapping = [
        ("22236190257152230734072384989078022678668623632845667064092647926650433082029447844204680874", str(p["hy_e"])),
        ("63074344136916580401139356735235755205226190032995592475242478040569424090626357106548756154", str(p["hx_e"])),
        ("119844705997711254795509707021916447369104150355856398583827617182610616845565646828985604737", str(p["ho_e"])),
        ("53358443077050889017252291435463940864002672340632400478192742217748309307464584877448459764", str(p["he_e"])),
        ("40838153879764349667066971746157732526557566400149925411149830113918991008596909262344075280", str(p["hi_e"])),
        ("160682859877475604462576678768074179895661716756006323994977447296529607854162556091329680017", str(p["output_e"])),
        ("161406092340501410911279372595433541288684984458591896268755411247831850616374551752128301012", str(p["K_opt"])),
    ]
    for rel in ("Submission/Shell/Gate.lean", "Submission/Paint/Price.lean"):
        txt = (REF / rel).read_text()
        # Only replace literals that appear in this file
        for old, new in mapping:
            if old in txt:
                txt = txt.replace(old, new)
        (DST / rel).write_text(txt)


def write_parameters(tb: Dict[str, object], p: Dict[str, int]) -> None:
    text = f"""/- OPT_12 two-sided 5-parameter tilt schedule for 3SUM (Z) < 1.81898960540. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Phase.Bills
import Submission.Paint.Price
import Submission.Shell.Make
import Submission.Joint.Final

noncomputable section
open scoped Classical
namespace Boost.Paint
open Shell Joint Offset Filter Fintype

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 1024

namespace Parameters

private abbrev unitSize : ℕ := {UNIT_SIZE}
private abbrev position : ℕ := {p["position"]}
private abbrev k : ℕ := {K_PARAM}
private abbrev color : ℕ := position+k
private abbrev other : ℕ := unitSize-position-1
private abbrev trial : ℕ := {p["trial"]}
private abbrev b : ℕ := {p["b_param"]}
private abbrev g : ℕ := {p["g"]}
private abbrev u : ℕ := {p["u"]}
private abbrev lock : ℕ := {p["lock"]}
private abbrev rest : ℕ := g-lock
private abbrev tint : ℕ := {p["tint"]}
private abbrev c : ℕ := u-tint+1
private abbrev charge : ℕ := {p["charge"]}
private abbrev rate : ℕ := 2*u-tint
private abbrev block : ℕ := {p["block"]}
private abbrev tagG : ℕ := {p["tagG"]}
private abbrev shiftG : ℕ := {p["shiftG"]}
private abbrev digits (a : ℕ) : ℕ := {10**105}*a
private abbrev down (a : ℕ) : ℕ := {DOWN_C}*a
private abbrev up (a : ℕ) : ℕ := {UP_C}*a
private abbrev width := down (tagG+shiftG)
private abbrev upperWidth := up (tagG+shiftG)
private abbrev loss := {LOSS}
private abbrev scale : ℕ := {p["scale_p"]}
private abbrev time : ℕ := {p["time_p"]}

private theorem below (a B : ℕ) : 2^(down a*B) ≤ 7^(digits a*B) := by
  have h : 2^{DOWN_C} ≤ (7:ℕ)^{10**105} := by
    have hh := Phase.powerLower_ok 7 1 {10**105} {DOWN_C} (by decide +kernel) (by decide)
    simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at hh
    exact_mod_cast hh
  unfold down digits
  rw [mul_assoc,mul_assoc,pow_mul 2,pow_mul 7]
  exact Nat.pow_le_pow_left h (a*B)

private theorem above (a B : ℕ) : 7^(digits a*B) ≤ 2^(up a*B) := by
  have h : 7^{10**105} ≤ (2:ℕ)^{UP_C} := by
    have hh := Phase.power_ok 7 1 {10**105} {UP_C} (by decide +kernel) (by decide)
    simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at hh
    exact_mod_cast hh
  unfold up digits
  rw [mul_assoc,mul_assoc,pow_mul 7,pow_mul 2]
  exact Nat.pow_le_pow_left h (a*B)

private def fold (p m n : ℕ) (he : m=n*k) : Vec p m ≃+ Wrd (Vec p n) k := by
  subst m
  exact {{ toFun := Bridge.pack, invFun := Packing.unpack,
          left_inv := fun x => Bridge.pack_inj (Packing.pack_unpack _),
          right_inv := Packing.pack_unpack, map_add' := by intros; rfl }}

private def merge (p m n t : ℕ) (he : m+n=t) : Vec p m × Vec p n ≃+ Vec p t := by
  subst t
  let split : Vec p (m+n) ≃+ Vec p m × Vec p n :=
    {{ toEquiv := (Fin.appendEquiv m n).symm, map_add' := by intros; rfl }}
  exact split.symm

private theorem color_bound (p l b c : ℕ) (hb : c ≤ b) (hp : 2 ^ b ≤ p) :
    (2*p)^(c*l) ≤ (p^l)^(c+1) := by
  rw [pow_mul,mul_pow,pow_right_comm p l (c+1),pow_succ' p c]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) hb).trans hp)) _

private theorem bit_bound (p l c : ℕ) (hb : c ≤ unitSize) (hp : 2^unitSize ≤ p) (h : 0 < p) :
    2^(c*(l*(Nat.log 2 p + 1))) ≤ (p^l)^(c+1) := by
  refine le_trans ?_ (color_bound p l unitSize c hb hp)
  rw [← mul_assoc,mul_comm (c*l),pow_mul,pow_succ']
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ h.ne')) _

private theorem box_bound (j m P : ℕ) (small : j+1 ≤ P) : (j+1)^m ≤ P^m :=
  Nat.pow_le_pow_left small _

private theorem color_bits (p l c b : ℕ) (hc : c ≤ b) (hb : 2^b ≤ p) :
    2^(c*l) ≤ (p^l)^1 := by
  rw [pow_one,pow_mul]; exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans hb) _

private def layers (p i j : ℕ) : Wrd (Vec p (i+j)) k ≃+ Wrd (Vec p i × Vec p j) k :=
  {{ toEquiv := Equiv.piCongrRight (fun _ => (merge p i j (i+j) rfl).symm.toEquiv)
    map_add' := by intro x y; funext a; exact map_add (merge p i j (i+j) rfl).symm _ _ }}

private theorem big (c B : ℕ) (hB : 0 < B) : c ≤ c * B := Nat.le_mul_of_pos_right c hB

private theorem capacity (p l m i w : ℕ) (hl : 0 < l)
    (ha : lock+i+({PHASE_K}+20)+6*block ≤ m*block)
    (hb : w*block+(lock+i)+4 ≤ {PHASE_K}*block) :
    let B := l*(Nat.log 2 p+1)
    let n := block*B
    Phase.Space p ({W0_408}*n) (lock*l) (i*l) {PHASE_K} n (m*n) ({tb["V_lock"]}*n) (w*n) := by
  let B := l*(Nat.log 2 p+1)
  have hB : 0 < B := Nat.mul_pos hl (Nat.succ_pos _)
  dsimp only
  constructor
  · rw [← add_mul lock,mul_assoc (lock+i)]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (big _ B hB) _) _) ?_
    rw [← add_mul,← mul_assoc 6,← add_mul,← mul_assoc m]
    exact Nat.mul_le_mul_right B ha
  · rw [mul_assoc lock]
    have ok : lock+({PHASE_K}+20)+6*block ≤ {tb["V_lock"]}*block := by decide
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (big _ B hB) _) _) ?_
    rw [← add_mul,← mul_assoc 6,← add_mul,← mul_assoc {tb["V_lock"]}]
    exact Nat.mul_le_mul_right B ok
  · rw [← add_mul lock,mul_assoc (lock+i)]
    refine le_trans (Nat.add_le_add_left (big 4 B hB) _) ?_
    rw [← mul_assoc w,← add_mul,← add_mul,← mul_assoc {PHASE_K}]
    exact Nat.mul_le_mul_right B hb
  · exact Nat.le_mul_of_pos_left _ (by decide)


private theorem at_size (placed : Curve.Aim) (p l : ℕ) [Fact p.Prime] (hp : 8 ≤ p) (hb : 2^unitSize ≤ p) (hl : 0 < l)
    (high : 2^1024 ≤ p) (hlg : (2^({PHASE_K}+20)*({PHASE_R}+1)^2) ≤ l) :
    JointOracle (Vec p (1*l) × Vec p (other*l)) (Vec p (position*l)) (Vec p (color*l))
      ((p^l)^trial) := by
  let B := l*(Nat.log 2 p+1)
  let n := block*B
  let v := digits (tagG+shiftG)*B
  let tagCount := digits (tagG*k)*B
  let shiftCount := digits (shiftG*k)*B
  let P := p^l
  let N := P^scale
  let T := P^time
  let r := N^{p["K_opt"]}*P
  have h : 0 < p := lt_of_lt_of_le (by decide) hp
  have hP : 2 ≤ P := (show 2 ≤ p from le_trans (by decide) hp).trans (Nat.le_self_pow hl.ne' _)
  have hn : 0 < P := lt_of_lt_of_le (by decide) hP
  have hN : 2 ≤ N := hP.trans (Nat.le_self_pow (by decide : scale ≠ 0) _)
  have hB : 0 < B := Nat.mul_pos hl (Nat.succ_pos _)
  have nlarge : 65536 ≤ n := (show 65536 ≤ block by decide).trans (Nat.le_mul_of_pos_right _ hB)
  have bits (i : ℕ) (hi : i ≤ unitSize) : 2^(i*B) ≤ P^(i+1) := bit_bound p l i hi hb h
  have groups (i : ℕ) : p^(i*l) = P^i := by unfold P; rw [mul_comm i l,pow_mul]
  have cb (i : ℕ) (hi : i ≤ unitSize) : (2*p)^(i*l) ≤ P^(i+1) := color_bound p l unitSize i hi hb
  have small : R k ≤ P^1 := by
    rw [pow_one]
    exact (show R k ≤ 2^1024 by decide).trans (high.trans (Nat.le_self_pow hl.ne' _))
  have small2 : (k+1)^2 ≤ P^1 := (Nat.le_mul_of_pos_left _ (by decide : 0 < 1024)).trans small
  have small1 : k+1 ≤ P := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (by simpa using small2)
  have gr := (merge p (1*l) (other*l) (1*l+other*l) rfl).trans
    (fold p _ (g*l) (by rw [← add_mul,mul_right_comm]; rfl))
  have ep := fold p (position*l) (u*l) (by rw [mul_right_comm u l]; rfl)
  have cp := (fold p (color*l) (tint*l+c*l) (by rw [← add_mul,mul_right_comm (tint+c) l]; rfl)).trans
    (layers p (tint*l) (c*l))
  intro I ns s env D
  refine compress (T := T^k) (b := P^trial) (by decide : 0 < k) gr ep cp ?_ ?_ D
  · simp only [Vec,card_fun,card_fin,ZMod.card,groups]
    unfold T
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right hn (by decide)
  let parts := (merge p (lock*l) (rest*l) (g*l) (by rw [← add_mul]; rfl)).symm
  let s := {p["s_tag"]}
  let j := rest+(u+tint)-s
  let I₀ := Phase.Bills.income n
  have hlarge : (2^({PHASE_K}+20)*({PHASE_R}+1)^2) ≤ {W0_408}*n := by
    refine hlg.trans ((Nat.le_mul_of_pos_right l (Nat.succ_pos (Nat.log 2 p))).trans ?_)
    exact (Nat.le_mul_of_pos_left B (by decide : 0 < block)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have riches : Phase.Rich I₀ p (lock*l) (j*l) (rest*l) {PHASE_K} n := by
    have xx := capacity p l {tb["U_left"]} j 0 hl (by unfold j s; decide) (by unfold j s; decide)
    simp only [zero_mul] at xx
    exact Phase.Bills.rich hlarge xx (capacity p l {tb["U_right"]} rest {F_ROW_408} hl (by decide) (by decide))
  have ht' : 2^(s*l*(Nat.log 2 p+1)+1) ≤ 7^tagCount := by
    rw [mul_assoc s]
    refine le_trans (Nat.pow_le_pow_right (by decide) ?_) (below (tagG*k) B)
    refine le_trans (Nat.add_le_add le_rfl (big 1 B hB)) ?_
    rw [← add_mul]; exact Nat.mul_le_mul_right B (show s+1 ≤ down (tagG*k) by unfold s; decide)
  have tagTop : 7^tagCount ≤ 2^({TAG_408}*n) := by
    rw [← mul_assoc {TAG_408} block B]
    exact (above _ B).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide)))
  have shiftTop : 7^shiftCount ≤ 2^({SHIFT_408}*n) := by
    rw [← mul_assoc {SHIFT_408} block B]
    exact (above _ B).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide)))
  have length : k*v = tagCount+shiftCount := by
    unfold tagCount shiftCount v; rw [← mul_assoc,← add_mul]; rfl
  have labelTop : 7^(k*v) ≤ 2^({LABEL_408}*n) := by
    rw [length,pow_add]; exact (Nat.mul_le_mul tagTop shiftTop).trans_eq (by rw [← pow_add]; rw [← add_mul])
  have bottom : 2^({LABEL_408}*n) ≤ 7^(k*v) * 2^(loss*B) := by
    rw [length,show tagCount+shiftCount = digits ((tagG+shiftG)*k)*B by unfold tagCount shiftCount; rw [← add_mul]; rfl]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (below _ B))
    rw [← pow_add,← add_mul,← mul_assoc {LABEL_408} block B]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨board,inst,row,thin,canon,fixed,rep,ha,hd,hz⟩ := make (p := p) (c := g*l) (u := u*l) (l := tint*l)
    (j := j*l) (k := s*l) nlarge length tagTop shiftTop bottom parts (le_trans (by decide) hp)
    (by rw [← add_mul u tint,← add_mul rest,← add_mul j,
        show rest+(u+tint) = j+s by unfold j s; decide])
    I₀ (fun form => Phase.Bills.fits form _) riches (Nat.mul_le_mul_right n (by decide)) (Nat.mul_le_mul_right n (by decide)) ht'
  have hr : N^{p["K_opt"]} < r := lt_of_eq_of_lt (mul_one _).symm (Nat.mul_lt_mul_of_pos_left hP (by positivity))
  have hT : 0 < T := pow_pos hn _
  have body : card (Turn.Body ({G_S_408}*n) (Nat.pair tagCount ({F_ROW_408}*n))) ≤ P^({p["body_c"]}*block+1) := by
    rw [Wheel.Sites.Site.body_pair_card]
    refine (Nat.mul_le_mul_right _ tagTop).trans ?_
    rw [← pow_add,show {TAG_408}*n+({G_S_408}*n+{F_ROW_408}*n)={p["body_c"]}*n by rw [← add_mul,← add_mul],← mul_assoc {p["body_c"]} block B]
    exact bits _ (by decide)
  have gamma : R k * 2^({p["body_c"]}*n-width*B*b) ≤ P^({p["body_c"]}*block-width*b+1+1) := by
    rw [← mul_assoc {p["body_c"]} block B,mul_right_comm width,← Nat.sub_mul,pow_add P _ 1,mul_comm (P^(_+1))]
    exact Nat.mul_le_mul small (bits _ (by decide))
  have labelPay : 7^(k*v) ≤ P^({LABEL_408}*block+1) := by
    refine labelTop.trans ?_
    rw [← mul_assoc {LABEL_408} block B]; exact bits _ (by decide)
  have repPay : 2^({p["repPay_c"]}*n+loss*B+5) ≤ P^({p["repPay_c"]}*block+loss+1+1) := by
    rw [pow_add,← mul_assoc {p["repPay_c"]} block B,← add_mul,pow_add P _ 1]
    exact Nat.mul_le_mul (bits _ (by decide)) ((show 2^5 ≤ R k by decide).trans small)
  have tokens : 2^({p["repPay_c"]}*n-{tb["gain"]}*n+loss*B+7) ≤ P^({p["repPay_c"]}*block-{tb["gain"]}*block+loss+1+1) := by
    rw [pow_add,← mul_assoc {p["repPay_c"]} block B,← mul_assoc {tb["gain"]} block B,← Nat.sub_mul,← add_mul,pow_add P _ 1]
    exact Nat.mul_le_mul (bits _ (by decide)) ((show 2^7 ≤ R k by decide).trans small)
  have spend : R k * 2^({p["body_c"]}*n-width*B*b-{tb["drop"]}*n) ≤ P^({p["body_c"]}*block-width*b-{tb["drop"]}*block+1+1) := by
    rw [← mul_assoc {p["body_c"]} block B,mul_right_comm width,← Nat.sub_mul,← mul_assoc {tb["drop"]} block B,
      ← Nat.sub_mul,pow_add P _ 1,mul_comm (P^(_+1))]
    exact Nat.mul_le_mul small (bits _ (by decide))
  have slim : card (Turn.Body ({G_S_408}*n) (Nat.pair tagCount ({F_ROW_408}*n))) / 2^({tb["drop"]}*n) ≤
      P^({p["body_c"]}*block-{tb["drop"]}*block+1) := by
    refine le_trans ?_ (bits _ (by decide))
    refine Nat.div_le_of_le_mul ?_
    rw [Wheel.Sites.Site.body_pair_card]
    refine (Nat.mul_le_mul_right _ tagTop).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by rw [← add_mul,← add_mul,← mul_assoc _ block B,← mul_assoc _ block B,← add_mul]; exact Nat.mul_le_mul_right _ (by decide))
  have hdro : {tb["drop"]}*n ≤ {p["body_c"]}*n-width*B*b := by
    rw [← mul_assoc {p["body_c"]} block B,mul_right_comm width,← Nat.sub_mul,← mul_assoc {tb["drop"]} block B]
    exact Nat.mul_le_mul_right _ (by decide)
  intro I' scale' len' env' D'
  refine priced placed (J := k) (b := b) (v := v) (W := P^rate) (Ω := P^charge)
    (drop := {tb["drop"]}*n) (bodyBits := {p["body_c"]}*n) (free := {G_S_408}*n-{tb["drop"]}*n)
    (o := {p["repPay_c"]}*n-{tb["gain"]}*n+loss*B+7) board (roster := inst) row canon rep thin hdro (Nat.sub_le ..) parts fixed ha hd hz
    labelTop (below (tagG+shiftG) B) (above (tagG+shiftG) B) rfl (by decide) (by decide) (by decide)
    hN hr ?_ ?_ ?_ ?_ ?_ ?_ hT ?_ ?_ ?_ ?_ ?_ (pow_pos hn _) ?_ ?_ ?_ D'
  · rw [groups,← pow_mul P]
    unfold N; rw [← pow_mul P]; exact Nat.pow_le_pow_right hn (by decide)
  · rw [groups,← pow_mul P]
    unfold N; rw [← pow_mul P]; exact Nat.pow_le_pow_right hn (by decide)
  · rw [groups]
    refine (Nat.mul_le_mul_right _ (show 2 ≤ P^1 by simpa using hP)).trans ?_
    unfold N; simp only [← pow_mul P,← pow_add P]; exact Nat.pow_le_pow_right hn (by decide)
  · have labels := bits (upperWidth*((b+1)*k+k)) (by decide)
    rw [mul_right_comm upperWidth] at labels
    refine (Nat.mul_le_mul (show 2 ≤ P^1 by simpa using hP) (Nat.mul_le_mul (box_bound k k P small1)
      (Nat.mul_le_mul (Nat.pow_le_pow_left tokens k) labels))).trans ?_
    unfold N; simp only [← pow_mul P,← pow_add P]
    exact Nat.pow_le_pow_right hn (by decide)
  · rw [← add_mul u tint]
    refine (Nat.pow_le_pow_left (cb (u+tint) (by decide)) k).trans ?_
    unfold N; simp only [← pow_mul P]; exact Nat.pow_le_pow_right hn (by decide)
  · have low : P^c ≤ (2*p)^(c*l) := by rw [← groups]; exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _
    refine le_trans ?_ (Nat.mul_le_mul_left r (Nat.pow_le_pow_left low k))
    unfold r N
    rw [groups,groups,groups]
    simp only [← pow_add P,← pow_mul P,← pow_succ P]
    exact Nat.pow_le_pow_right hn (by decide)
  · refine (Nat.mul_le_mul labelPay small2).trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
  · refine (Nat.mul_le_mul (box_bound k k P small1) (Nat.mul_le_mul_left r
      (Nat.pow_le_pow_left (cb c (by decide)) k))).trans ?_
    unfold r N T
    simp only [← pow_mul P,← pow_succ P,← pow_add P]
    exact Nat.pow_le_pow_right hn (by decide)
  · unfold n
    rw [groups,groups,← mul_assoc {G_S_408},← mul_assoc {tb["drop"]},← Nat.sub_mul,← mul_assoc {LABEL_408},mul_right_comm width,
      ← add_mul,← Nat.sub_mul]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul small (bits _ (by decide)))).trans ?_
    rw [← pow_add,← pow_add,← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
  · exact gamma.trans (Nat.pow_le_pow_right hn (by decide))
  · have col : 2^(c*l) ≤ P^1 := color_bits p l c unitSize (by decide) hb
    have tintBits := color_bits p l (2*tint) unitSize (by decide) hb
    rw [mul_assoc 2 tint,pow_mul 2 2] at tintBits
    have four : 4^(tint*l) ≤ P^1 := tintBits
    have three : 3 ≤ P^1 := (show 3 ≤ R k by decide).trans small
    have power : p^(2*(tint*l)) = P^(2*tint) := by rw [← mul_assoc,groups]
    rw [groups]
    constructor
    · unfold n
      rw [← mul_assoc {LABEL_408} block,mul_right_comm width,← Nat.sub_mul]
      refine (Nat.mul_le_mul (Nat.mul_le_mul small (bits _ (by decide)))
        (Nat.mul_le_mul_right _ slim)).trans ?_
      simp only [← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
    · rw [groups]
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ gamma))).trans ?_
      simp only [← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
    · rw [groups]
      refine (Nat.mul_le_mul_left _ spend).trans ?_
      simp only [← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
    · rw [power,groups]
      refine (Nat.mul_le_mul col (Nat.mul_le_mul four (Nat.mul_le_mul_right _ three))).trans ?_
      unfold T; simp only [← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
    · rw [power]
      refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul four (Nat.mul_le_mul_right _ three))).trans ?_
      unfold T; simp only [← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
  · rw [← add_mul u tint,← add_mul g,← add_mul g]
    exact (cb _ (by decide)).trans (Nat.pow_le_pow_right hn (by decide))
  · refine (Nat.mul_le_mul repPay (Nat.mul_le_mul labelPay ((show 128 ≤ R k by decide).trans small))).trans ?_
    rw [← pow_add,← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
  · exact body.trans (Nat.pow_le_pow_right hn (by decide))

end Parameters

open Parameters in
theorem paid (placed : Curve.Aim) :
    EndStatement.ThreeSum.SolvedInTime (({p["fc"]} : Rat) / {p["fd"]}) := by
  apply Joint.fromJoint
  filter_upwards [eventually_ge_atTop (2^unitSize), eventually_ge_atTop 8,
    eventually_ge_atTop (2^1024)] with p hb hp high
  intro inst
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (2^({PHASE_K}+20)*({PHASE_R}+1)^2)] with l ht hlg
  intro _
  exact at_size placed p l hp hb ht high hlg

end Boost.Paint

#print axioms Boost.Paint.paid
"""
    (DST / "Submission/Paint/Parameters.lean").write_text(text)


def write_joint_and_top(p: Dict[str, int]) -> None:
    g_minus_1 = p["g"] - 1
    u = p["u"]
    color = p["color"]
    trial = p["trial"]
    other = p["other"]
    tk1 = p["time_p"] * K_PARAM + 1
    ram_m1 = p["ram_num"] - 1
    ram_num = p["ram_num"]
    ram_den = p["ram_den"]
    fa, fb, fc, fd = p["fa"], p["fb"], p["fc"], p["fd"]

    # Check exact string constants in REF FinalParams, FinalSchedule, Final
    fp_ref = (REF / "Submission/Joint/FinalParams.lean").read_text()
    fp_map = [
        ("63074344138178067283877688343258542339930905137100116275902389890074273651437745588361283286589875722889178011999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999", str(other)),
        ("36925655861821932716122311656741457660069094862899883724097610109925726348562254411638716713410124277110821988000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000", str(p["position"])),
        ("36925655861821932716122311656741457660069094862899883724097610109925726348562254411638716713410124277110821988000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000", str(color)),
        ("144973305128433407598618403254591599707950798989353025757019469055820521038073892112496757301780960802128370300588642687993820091310474618844345442884771128075316483955645208764413702217222767279642582408128659200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001", str(trial)),
        ("181898960990255340314740714911333057368019893852252909481117079165746247386636146524135474015191085079239192288588642687993820091310474618844345442884771128075316483955645208764413702217222767279642582408128659200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001", str(tk1)),
        ("1455191687922042722517925719290664458944159150818023275848936633325969979093089172193083792121528680633913538308709141503950560730483796950754763543078169024602531871645161670115309617737782138237140659265029273600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009", str(ram_m1)),
        ("1455191687922042722517925719290664458944159150818023275848936633325969979093089172193083792121528680633913538308709141503950560730483796950754763543078169024602531871645161670115309617737782138237140659265029273600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010", str(ram_num)),
        (str(TAU_432_NUM), str(fc)),
        (str(TAU_432_DEN), str(fd)),
    ]
    for rel in ("Submission/Joint/FinalParams.lean", "Submission/Joint/FinalSchedule.lean", "Submission/Joint/Final.lean"):
        txt = (REF / rel).read_text()
        for old, new in fp_map:
            if old in txt:
                txt = txt.replace(old, new)
        (DST / rel).write_text(txt)

    rounding_text = f"""/- OPT_12 sharp 40-digit Farey rounding for 3SUM (Z) < 1.81898960540. -/
/- Apache-2.0. Extends ErdosMath-432 / Luka Spinoti / Tao He. -/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

namespace Boost.Joint.Rounding

/-- Exact exponent in FinalSchedule.cost_le, before the strict compiler step. -/
def rate : ℚ :=
  ({ram_num} : ℚ) /
  {ram_den}

def upper : ℚ :=
  ({fc} : ℚ) / {fd}

theorem strict : rate < upper := by decide +kernel

theorem admissible :
    {fc} < 10^40 ∧
    0 < {fd} ∧
    {fd} < 10^40 ∧
    Nat.Coprime {fc} {fd} := by
  decide +kernel

/-- A fraction strictly between two Farey neighbors needs at least the sum
of their numerators. No coprimality assumption on p and q is needed. -/
private theorem gap {{a b c d p q : ℕ}} (adj : c*b = a*d+1)
    (left : a*q < p*b) (right : p*d < c*q) : a+c ≤ p := by
  have h₁ := Nat.mul_le_mul_left c (Nat.succ_le_of_lt left)
  have h₂ := Nat.mul_le_mul_left a (Nat.succ_le_of_lt right)
  rw [Nat.mul_succ] at h₁ h₂
  have eq : c*(p*b) + a*(c*q) = c*(a*q) + a*(p*d) + p := by
    calc
      _ = (c*b)*p + a*(c*q) := by ring
      _ = _ := by rw [adj]; ring
  omega

private theorem cross {{a b c d : ℕ}} (hb : 0 < b) (hd : 0 < d)
    (h : (a : ℚ) / b < (c : ℚ) / d) : a*d < c*b := by
  have t := (div_lt_div_iff₀ (by exact_mod_cast hb : (0 : ℚ) < b)
    (by exact_mod_cast hd : (0 : ℚ) < d)).mp h
  exact_mod_cast t

private theorem minimal {{a b c d : ℕ}} (hb : 0 < b) (hd : 0 < d)
    (adj : c*b = a*d+1) (tooBig : 10^40 ≤ a+c) (below : (a : ℚ) / b < rate)
    {{p q : ℕ}} (hp : p < 10^40) (hq : 0 < q) (h : rate < (p : ℚ) / q) :
    (c : ℚ) / d ≤ (p : ℚ) / q := by
  apply le_of_not_gt
  intro right
  exact (not_le_of_gt hp) (tooBig.trans
    (gap adj (cross hb hq (below.trans h)) (cross hq hd right)))

/-- Even allowing denominators of arbitrary size, no smaller rational
above this rate has a numerator of at most 40 decimal digits. -/
theorem optimal {{p q : ℕ}} (hp : p < 10^40) (hq : 0 < q) (h : rate < (p : ℚ) / q) :
    upper ≤ (p : ℚ) / q := by
  exact minimal (a := {fa})
    (b := {fb})
    (c := {fc})
    (d := {fd})
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hp hq h

end Boost.Joint.Rounding
"""
    (DST / "Submission/Joint/Rounding.lean").write_text(rounding_text)

    dec_str = f"{Decimal(fc) / Decimal(fd):.20f}"
    sub_text = f"""/- OPT_12 two-sided 5-parameter tilt + direct Chord + BL2x2 proof for 3SUM (Z). -/
/- Extends ErdosMath-432 (Jerry Jiaheng Chen, Rasmus Østergaard, Luka Spinoti, Tao He),
   Max Petersen (mvp593/math), Yilin Liu, and OpenAI (openai/math, Submission/OAI).
   Apache-2.0; see LICENSE, LICENSE-3SUM, and NOTICE. -/
/-
Proves the 3SUM exponent
{fc}/{fd}
(about {dec_str}, strictly below 1.81898960540 and strictly below bigospeedrun.com's
1.8189896065625534032 and ErdosMath-432's 1.8189896099025534031...).
-/
import Submission.Curve.Places
import Submission.Paint.Parameters
import Submission.Joint.Rounding

theorem Race.bound : EndStatement.ThreeSum.SolvedInTime (({fc} : Rat) / {fd}) :=
  Boost.Paint.paid Boost.Curve.placed

#print axioms Race.bound

theorem Race.improves :
    ({fc} : Rat) / {fd} <
    ({TAU_432_NUM} : Rat) / {TAU_432_DEN} := by
  decide +kernel

#print axioms Race.improves

theorem Race.improves390 :
    ({fc} : Rat) / {fd} <
    ({TAU_390_NUM} : Rat) / {TAU_390_DEN} := by
  decide +kernel

#print axioms Race.improves390

theorem Race.beatsLeaderboard :
    ({fc} : Rat) / {fd} <
    (18189896065625534032 : Rat) / 10000000000000000000 := by
  decide +kernel

#print axioms Race.beatsLeaderboard

/-- The target is `Boost.Joint.Rounding.upper`: strictly above the exact RAM rate,
and no rational above that rate with a numerator below `10^40` is smaller. -/
theorem Race.sharp : (({fc} : Rat) / {fd}) =
    Boost.Joint.Rounding.upper ∧ Boost.Joint.Rounding.rate < Boost.Joint.Rounding.upper :=
  ⟨rfl, Boost.Joint.Rounding.strict⟩

#print axioms Race.sharp
#print axioms Boost.Joint.Rounding.optimal

theorem Race.belowTarget :
    ({fc} : Rat) / {fd} <
    (9094948027 : Rat) / 5000000000 := by
  decide +kernel

#print axioms Race.belowTarget
"""
    (DST / "Submission.lean").write_text(sub_text)

    verify_text = f"""import Submission

example : EndStatement.ThreeSum.SolvedInTime
    (({fc} : Rat) / {fd}) :=
  Race.bound

example : ({fc} : Rat) / {fd} <
    (18189896065625534032 : Rat) / 10000000000000000000 := Race.beatsLeaderboard

example : ({fc} : Rat) / {fd} <
    (9094948027 : Rat) / 5000000000 := Race.belowTarget

#check Race.bound
#check Race.beatsLeaderboard
#check Race.belowTarget
#print axioms Race.bound
#print axioms Race.beatsLeaderboard
#print axioms Race.belowTarget
"""
    (DST / "VerifyTarget.lean").write_text(verify_text)


def main() -> None:
    check_only = "--check-only" in sys.argv
    sha = hashlib.sha256((DST / "Submission/EndStatement.lean").read_bytes()).hexdigest()
    assert sha == END_STMT_SHA256, f"EndStatement SHA mismatch: {sha}"
    print(f"[SHA256] EndStatement.lean = {sha} (OK)")

    tb = build_opt12_tables()
    p = build_params(tb)
    dims = (DIMS_A, DIMS_B, DIMS_C, p["d_l"], p["d_m"], p["d_u"], p["d_v"], p["d_w"], p["K_opt"])

    if check_only:
        print("[DRY RUN] Checking RayBeyond, Highways, BL2x2, Nets without writing...")
    verify_ray_beyond(dims)
    bl = build_and_write_bl2x2(dims)
    if check_only:
        print("[DRY RUN] Done (skipping writes).")
        return

    write_phase_table(DST / "Submission/Phase/Lefttable.lean", "leftTable", tb["left_enc"], (3, 4, 5, 6), "leftTable")
    write_phase_table(DST / "Submission/Phase/Righttable.lean", "rightTable", tb["right_enc"], (1, 2, 3, 4), "rightTable")
    write_phase_table(DST / "Submission/Phase/Pairtable.lean", "pairTable", {7: tb["pair_enc"]}, (7,), "pairTable")
    write_bills(DST / "Submission/Phase/Bills.lean", tb)
    print("[WROTE] Phase/{Lefttable,Righttable,Pairtable,Bills}.lean")

    write_dimension(DST / "Submission/Chord/Dimension.lean", dims)
    write_park(DST / "Submission/Chord/Park.lean")
    update_highways(dims)
    write_bl2x2_files(dims, bl)
    write_round(DST / "Submission/Chord/Round.lean", bl)
    print("[WROTE] Chord/{Dimension,Park,Highway{0,1,2,3,6,7},HighwayBL0..3,Round}.lean")

    update_nets(dims)
    print("[WROTE] Chord/Net0..11.lean")

    write_curve_files(dims, p)
    write_gate_and_price(p)
    write_parameters(tb, p)
    write_joint_and_top(p)
    print("[WROTE] Curve/{Aim,Rank,Places}.lean, Shell/Gate.lean, Paint/{Price,Parameters}.lean, Joint/{FinalParams,FinalSchedule,Final,Rounding}.lean, Submission.lean, VerifyTarget.lean")

    # Save exact summary json for docs/paper
    import json
    summary = dict(
        fc=str(p["fc"]),
        fd=str(p["fd"]),
        decimal_40=f"{Decimal(p['fc']) / Decimal(p['fd']):.40f}",
        ram_decimal_25=f"{Decimal(p['ram_num']) / Decimal(p['ram_den']):.25f}",
        diff_vs_bsr=f"{Decimal(p['fc']) / Decimal(p['fd']) - Decimal(18189896065625534032) / Decimal(10**19):+.12e}",
        diff_vs_432=f"{Decimal(p['fc']) / Decimal(p['fd']) - Decimal(TAU_432_NUM) / Decimal(TAU_432_DEN):+.12e}",
        U_left=str(tb["U_left"]),
        U_right=str(tb["U_right"]),
        V_lock=str(tb["V_lock"]),
        drop=str(tb["drop"]),
        gain=str(tb["gain"]),
        dims=[str(x) for x in dims],
        block=str(p["block"]),
        end_statement_sha256=sha,
    )
    (DST / "opt12_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("[DONE] Saved opt12_summary.json")


if __name__ == "__main__":
    main()
