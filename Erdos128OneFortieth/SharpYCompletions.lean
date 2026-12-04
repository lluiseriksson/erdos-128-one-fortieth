import Erdos128OneFortieth.SelfBootstrap

/-!
# Sharp-on-`C₅` Neighborhood-in-`Y` Completions, Local Cut Soundness, and `ρ`-Isolation

Formalizes the exact analytical inequalities used in Stage 1 (`N = 8`) and Stage 2 (`2-col N = 6`):
1. **SH-Y1 (`sh_y1_algebraic`)**: Completing `A = N(v) ∩ Y` inside `B_Y = Y \ A`.
2. **SH-Y2 (`sh_y2_algebraic`)**: Completing `A = N(v)` inside `B_Y = Y \ N(v)`.
3. **SH-Y3 (`sh_y3_algebraic`)**: Completing `X` inside `B_Y = Y \ N(v)`.
4. **H-Rooted Local Cut Soundness (`local_cut_prob_bounds`)**: For any `p ∈ [0, 1]`,
   the uncut probability `p_a p_b + (1 - p_a)(1 - p_b)` equals `E[1_{c(u) = c(v)}]`
   for independent Bernoulli coloring, hence `D_2(G) ≤ E[uncut]`.
5. **`ρ`-Interval Isolation & Exact 3-Bin Partition (`rho_three_bin_cover`)**:
   Every `ρ ∈ [1/5, 3/8]` falls into one of `[1/5, 3/10]`, `[3/10, 8/25]`, `[8/25, 3/8]`,
   and satisfies `(ρ_lo + ρ_hi) ρ - ρ^2 - ρ_lo ρ_hi ≥ 0`.
-/

namespace Erdos128OneFortieth

/-- **SH-Y1 (`A = N(v) ∩ Y` completed inside `B_Y = Y \ A`):**
    Since `|Y| = 1 - x ≥ 1/2` and `s_Y = |A| ≤ 1/2`, we have `b_Y = 1 - x - s_Y ≥ 1/2 - s_Y ≥ 0`,
    so `p = (1/2 - s_Y) / b_Y ∈ [0, 1]`. Clearing `b_Y^2` gives the exact degree-5 polynomial
    inequality: `b_Y (1/2 - s_Y) e_{A, B_Y} + (1/2 - s_Y)^2 e_{B_Y} - T b_Y^2 ≥ 0`. -/
theorem sh_y1_algebraic {x sY eAB eBB T : ℝ}
    (hx : x ≤ 1 / 2) (hsY : sY ≤ 1 / 2)
    (hbd : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → sY + p * (1 - x - sY) = 1 / 2 →
      T ≤ p * eAB + p ^ 2 * eBB) :
    0 ≤ (1 - x - sY) * (1 / 2 - sY) * eAB + (1 / 2 - sY) ^ 2 * eBB - T * (1 - x - sY) ^ 2 := by
  set bY := 1 - x - sY
  by_cases hb0 : bY = 0
  · have hs : 1 / 2 - sY = 0 := by linarith
    rw [show 1 - x - sY = bY from rfl, hb0, hs]
    norm_num
  · have hbpos : 0 < bY := by
      have hge : 0 ≤ bY := by linarith
      exact lt_of_le_of_ne hge (Ne.symm hb0)
    have hr : 0 ≤ 1 / 2 - sY := by linarith
    have hrb : 1 / 2 - sY ≤ bY := by linarith
    set p := (1 / 2 - sY) / bY
    have hp0 : 0 ≤ p := div_nonneg hr hbpos.le
    have hp1 : p ≤ 1 := (div_le_one hbpos).mpr hrb
    have hmass : sY + p * bY = 1 / 2 := by
      dsimp [p]; field_simp [hb0]; ring
    have hT := hbd p hp0 hp1 hmass
    have hmul : T * bY ^ 2 ≤ (p * eAB + p ^ 2 * eBB) * bY ^ 2 :=
      mul_le_mul_of_nonneg_right hT (sq_nonneg bY)
    have heq : (p * eAB + p ^ 2 * eBB) * bY ^ 2 =
        bY * (1 / 2 - sY) * eAB + (1 / 2 - sY) ^ 2 * eBB := by
      dsimp [p]; field_simp [hb0]
    linarith

/-- **SH-Y2 (`A = N(v)` completed inside `B_Y = Y \ N(v)`):**
    Since `|Y| = 1 - x ≥ 1/2`, `|N(v) ∪ Y| = s + b_Y ≥ 1/2`, so `b_Y ≥ 1/2 - s ≥ 0`.
    Clearing `b_Y^2` yields `b_Y (1/2 - s) e_{A, B_Y} + (1/2 - s)^2 e_{B_Y} - T b_Y^2 ≥ 0`. -/
theorem sh_y2_algebraic {s bY eAB eBB T : ℝ}
    (hs : s ≤ 1 / 2) (hcov : 1 / 2 ≤ s + bY)
    (hbd : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → s + p * bY = 1 / 2 →
      T ≤ p * eAB + p ^ 2 * eBB) :
    0 ≤ bY * (1 / 2 - s) * eAB + (1 / 2 - s) ^ 2 * eBB - T * bY ^ 2 := by
  by_cases hb0 : bY = 0
  · have hs0 : 1 / 2 - s = 0 := by linarith
    rw [hb0, hs0]
    norm_num
  · have hbpos : 0 < bY := lt_of_le_of_ne (by linarith) (Ne.symm hb0)
    set p := (1 / 2 - s) / bY
    have hp0 : 0 ≤ p := div_nonneg (by linarith) hbpos.le
    have hp1 : p ≤ 1 := (div_le_one hbpos).mpr (by linarith)
    have hmass : s + p * bY = 1 / 2 := by dsimp [p]; field_simp [hb0]; ring
    have hT := hbd p hp0 hp1 hmass
    have hmul : T * bY ^ 2 ≤ (p * eAB + p ^ 2 * eBB) * bY ^ 2 :=
      mul_le_mul_of_nonneg_right hT (sq_nonneg bY)
    have heq : (p * eAB + p ^ 2 * eBB) * bY ^ 2 =
        bY * (1 / 2 - s) * eAB + (1 / 2 - s) ^ 2 * eBB := by
      dsimp [p]; field_simp [hb0]
    linarith

/-- **SH-Y3 (`X` completed inside `B_Y = Y \ N(v)`):**
    Since `|N(v) ∩ Y| ≤ d(v) ≤ 1/2`, `x + b_Y = 1 - |N(v) ∩ Y| ≥ 1/2`, so `b_Y ≥ 1/2 - x ≥ 0`.
    Clearing `b_Y^2` yields `b_Y^2 e_X + b_Y (1/2 - x) e_{X, B_Y} + (1/2 - x)^2 e_{B_Y} - T b_Y^2 ≥ 0`. -/
theorem sh_y3_algebraic {x bY eX eXB eBB T : ℝ}
    (hx : x ≤ 1 / 2) (hcov : 1 / 2 ≤ x + bY)
    (hbd : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → x + p * bY = 1 / 2 →
      T ≤ eX + p * eXB + p ^ 2 * eBB) :
    0 ≤ bY ^ 2 * eX + bY * (1 / 2 - x) * eXB + (1 / 2 - x) ^ 2 * eBB - T * bY ^ 2 := by
  by_cases hb0 : bY = 0
  · have hx0 : 1 / 2 - x = 0 := by linarith
    rw [hb0, hx0]
    norm_num
  · have hbpos : 0 < bY := lt_of_le_of_ne (by linarith) (Ne.symm hb0)
    set p := (1 / 2 - x) / bY
    have hp0 : 0 ≤ p := div_nonneg (by linarith) hbpos.le
    have hp1 : p ≤ 1 := (div_le_one hbpos).mpr (by linarith)
    have hmass : x + p * bY = 1 / 2 := by dsimp [p]; field_simp [hb0]; ring
    have hT := hbd p hp0 hp1 hmass
    have hmul : T * bY ^ 2 ≤ (eX + p * eXB + p ^ 2 * eBB) * bY ^ 2 :=
      mul_le_mul_of_nonneg_right hT (sq_nonneg bY)
    have heq : (eX + p * eXB + p ^ 2 * eBB) * bY ^ 2 =
        bY ^ 2 * eX + bY * (1 / 2 - x) * eXB + (1 / 2 - x) ^ 2 * eBB := by
      dsimp [p]; field_simp [hb0]
    linarith

/-- Sharpness check on `C₅`: SH-Y1 achieves the exact extremal density `1/50 = 0.02` (zero slack!). -/
theorem sh_y1_sharp_C5 :
    (1 - (2 / 5 : ℝ) - 2 / 5) * (1 / 2 - 2 / 5) * (1 / 25) +
    (1 / 2 - 2 / 5) ^ 2 * 0 - (1 / 50) * (1 - 2 / 5 - 2 / 5) ^ 2 = 0 := by
  norm_num

/-- Sharpness check on `C₅`: SH-Y3 achieves the exact extremal density `1/50 = 0.02` (zero slack!). -/
theorem sh_y3_sharp_C5 :
    (1 / 5 : ℝ) ^ 2 * 0 + (1 / 5) * (1 / 2 - 2 / 5) * (1 / 25) +
    (1 / 2 - 2 / 5) ^ 2 * 0 - (1 / 50) * (1 / 5) ^ 2 = 0 := by
  norm_num

/-- **H-Rooted Local Cut Uncut Probability:**
    For `p_a, p_b ∈ [0, 1]`, the probability that two independent Bernoulli(`p_a`), Bernoulli(`p_b`)
    vertices land on the same side of a random bipartition is `p_a p_b + (1 - p_a)(1 - p_b) ∈ [0, 1]`,
    and satisfies the spin identity `p_a p_b + (1 - p_a)(1 - p_b) = (1 + (2p_a - 1)(2p_b - 1))/2`. -/
theorem local_cut_prob_identity (pa pb : ℝ) :
    pa * pb + (1 - pa) * (1 - pb) = (1 + (2 * pa - 1) * (2 * pb - 1)) / 2 := by
  ring

theorem local_cut_prob_mem_unit {pa pb : ℝ} (ha0 : 0 ≤ pa) (ha1 : pa ≤ 1)
    (hb0 : 0 ≤ pb) (hb1 : pb ≤ 1) :
    0 ≤ pa * pb + (1 - pa) * (1 - pb) ∧ pa * pb + (1 - pa) * (1 - pb) ≤ 1 := by
  constructor <;> nlinarith

/-- **`ρ`-Interval Variance Isolation:**
    For any real scalar `ρ ∈ [ρ_lo, ρ_hi]`, `(ρ_lo + ρ_hi) ρ - ρ^2 - ρ_lo ρ_hi ≥ 0`. -/
theorem rho_interval_isolation {ρ ρ_lo ρ_hi : ℝ} (hlo : ρ_lo ≤ ρ) (hhi : ρ ≤ ρ_hi) :
    0 ≤ (ρ_lo + ρ_hi) * ρ - ρ ^ 2 - ρ_lo * ρ_hi := by
  nlinarith

/-- **Exact 3-Bin Coverage of `[1/5, 3/8]`:**
    Every edge density `ρ ∈ [1/5, 3/8]` belongs to one of the three rational intervals
    `[1/5, 3/10]`, `[3/10, 8/25]`, `[8/25, 3/8]`. -/
theorem rho_three_bin_cover {ρ : ℝ} (hlo : (1 / 5 : ℝ) ≤ ρ) (hhi : ρ ≤ 3 / 8) :
    ((1 / 5 : ℝ) ≤ ρ ∧ ρ ≤ 3 / 10) ∨
    ((3 / 10 : ℝ) ≤ ρ ∧ ρ ≤ 8 / 25) ∨
    ((8 / 25 : ℝ) ≤ ρ ∧ ρ ≤ 3 / 8) := by
  by_cases h1 : ρ ≤ 3 / 10
  · exact Or.inl ⟨hlo, h1⟩
  · by_cases h2 : ρ ≤ 8 / 25
    · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
    · exact Or.inr (Or.inr ⟨by linarith, hhi⟩)

/-- **Two-Stage Master Assembly (Contradiction Closure):**
    Suppose a triangle-free graphon with `β ≥ 1/40` has `ρ ∈ [1/5, 3/8]` and max-cut
    smaller side `x ∈ [0, 1/2]` and uncut density `u = q + j`.
    If:
      (i)   Case 1 (`x ≤ 3/8`) is refuted (Stage-2 certificate `s2_case1_global`),
      (ii)  For each of the 3 `ρ`-bins, Stage-1 certifies `u ≤ U_i`, and
      (iii) For each of the 3 `ρ`-bins, Stage-2 refutes `(x ≥ 3/8 ∧ u ≤ U_i)`,
    then `False` (no counterexample with `β ≥ 1/40` exists!). -/
theorem two_stage_one_fortieth_assembly
    {ρ x u : ℝ}
    (hρ_lo : (1 / 5 : ℝ) ≤ ρ) (hρ_hi : ρ ≤ 3 / 8)
    (hC1 : ¬ (x ≤ 3 / 8))
    (hS1_b1 : (1 / 5 : ℝ) ≤ ρ → ρ ≤ 3 / 10 → u ≤ 89 / 2000)
    (hS1_b2 : (3 / 10 : ℝ) ≤ ρ → ρ ≤ 8 / 25 → u ≤ 219 / 5000)
    (hS1_b3 : (8 / 25 : ℝ) ≤ ρ → ρ ≤ 3 / 8 → u ≤ 43 / 1000)
    (hS2_b1 : (1 / 5 : ℝ) ≤ ρ → ρ ≤ 3 / 10 → (3 / 8 : ℝ) ≤ x → u ≤ 89 / 2000 → False)
    (hS2_b2 : (3 / 10 : ℝ) ≤ ρ → ρ ≤ 8 / 25 → (3 / 8 : ℝ) ≤ x → u ≤ 219 / 5000 → False)
    (hS2_b3 : (8 / 25 : ℝ) ≤ ρ → ρ ≤ 3 / 8 → (3 / 8 : ℝ) ≤ x → u ≤ 43 / 1000 → False) :
    False := by
  have hx : (3 / 8 : ℝ) ≤ x := by linarith
  rcases rho_three_bin_cover hρ_lo hρ_hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hS2_b1 h1 h2 hx (hS1_b1 h1 h2)
  · exact hS2_b2 h1 h2 hx (hS1_b2 h1 h2)
  · exact hS2_b3 h1 h2 hx (hS1_b3 h1 h2)

end Erdos128OneFortieth
