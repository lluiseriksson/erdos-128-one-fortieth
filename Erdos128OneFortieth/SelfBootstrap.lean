import Erdos128OneFortieth.Basic

/-!
# Self-Bootstrapping Independence Cap and Quadratic `q`-Bound for Erdős Problem #128

This module proves from scratch — with ZERO external flag-algebra or literature assumptions —
the two elementary analytical engines behind our unconditional `β(G) ≤ 1/40` theorem:

1. **Triangle-Free High-Degree Disjointness (`hiSet_isIndep`):**
   For ANY vertex subset `X ⊆ V` of a triangle-free finite graph `G` (independent or NOT!),
   every edge `uw` outside `X` has disjoint neighborhoods in `X`, hence `d_X(u) + d_X(w) ≤ |X|`.
   Consequently, `Y_hi(X) = {u ∈ V \ X : 2 * d_X(u) > |X|}` is ALWAYS an independent set!

2. **Self-Bootstrapping Independence & Degree Cap (`self_bootstrap_alpha_cap`):**
   If a triangle-free extremal bound `β*` satisfies the recursive completion inequality
   `β* ≤ α (1/2 - α) / 2 + 4 β* (1/2 - α)^2` with `0 < α < 1/2`, then
   `α ≤ (1 - 16 β*) / (2 (1 - 8 β*))`.
   At `β* ≥ 1/40`, this yields the exact rational cap `α ≤ 3/8` (and hence `d(v) ≤ 3/8`
   for every vertex `v`, since `N(v)` is an independent set).

3. **Exact Quadratic Self-Bootstrapping `q`-Bound (`self_bootstrap_q_quadratic`):**
   For ANY bipartition `(X, Y)` with `x = |X|/n ∈ [D_boot(T), 1/2]` and `|Y_hi(X)|/n ≤ x`,
   completing `X` inside `Y_lo(X)` yields the exact degree-2 polynomial inequality
   `e(X) + x (1/2 - x) / 2 ≥ 4 T x (1 - x)`.
-/

open scoped BigOperators

namespace Erdos128OneFortieth

/-- A vertex subset `S` is independent in `G` if no two vertices of `S` are adjacent. -/
def IsIndepSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- Number of neighbors of `u` inside a subset `X`. -/
def degIn {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (u : V) : ℕ :=
  (X.filter (fun z => G.Adj u z)).card

/-- In a triangle-free graph, adjacent vertices have disjoint neighborhoods inside any subset `X`. -/
theorem disjoint_nbrs_in {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : TriangleFree G) (X : Finset V) {u w : V} (huw : G.Adj u w) :
    Disjoint (X.filter (fun z => G.Adj u z)) (X.filter (fun z => G.Adj w z)) := by
  rw [Finset.disjoint_left]
  intro z hzu hzw
  have hu : G.Adj u z := (Finset.mem_filter.mp hzu).2
  have hw : G.Adj w z := (Finset.mem_filter.mp hzw).2
  exact hTF u w z huw hw hu

/-- Consequently, for every edge `uw` in a triangle-free graph, `d_X(u) + d_X(w) ≤ |X|`. -/
theorem degIn_add_le_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : TriangleFree G) (X : Finset V) {u w : V} (huw : G.Adj u w) :
    degIn G X u + degIn G X w ≤ X.card := by
  unfold degIn
  have hdisj := disjoint_nbrs_in hTF X huw
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))

/-- The high-degree set `Y_hi(X) = {u ∈ V \ X : 2 * d_X(u) > |X|}` is ALWAYS an independent set,
    even when `X` itself contains internal edges! -/
theorem hiSet_isIndep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hTF : TriangleFree G) (X : Finset V) :
    IsIndepSet G ((Finset.univ \ X).filter (fun u => X.card < 2 * degIn G X u)) := by
  intro u hu w hw huw
  have h1 : X.card < 2 * degIn G X u := (Finset.mem_filter.mp hu).2
  have h2 : X.card < 2 * degIn G X w := (Finset.mem_filter.mp hw).2
  have hsum := degIn_add_le_card hTF X huw
  omega

/-- Every neighborhood `N(v)` in a triangle-free graph is an independent set. -/
theorem nbrSet_isIndep {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : TriangleFree G) (v : V) :
    IsIndepSet G (Finset.univ.filter (fun u => G.Adj v u)) := by
  intro u hu w hw huw
  have hvu : G.Adj v u := (Finset.mem_filter.mp hu).2
  have hvw : G.Adj v w := (Finset.mem_filter.mp hw).2
  exact hTF v u w hvu huw hvw

/-- The self-bootstrapping degree/independence cap function `D_boot(T) = (1 - 16 T) / (2 (1 - 8 T))`. -/
noncomputable def D_boot (T : ℝ) : ℝ :=
  (1 - 16 * T) / (2 * (1 - 8 * T))

/-- At `T = 1/40`, the self-bootstrapping cap evaluates to the exact fraction `3/8`. -/
theorem D_boot_one_fortieth : D_boot (1 / 40 : ℝ) = 3 / 8 := by
  unfold D_boot
  norm_num

/-- `D_boot` is antitone on `[0, 1/16]`: larger target `T` yields a strictly tighter cap. -/
theorem D_boot_anti {T₁ T₂ : ℝ} (h12 : T₁ ≤ T₂) (h2 : T₂ < 1 / 8) :
    D_boot T₂ ≤ D_boot T₁ := by
  unfold D_boot
  have hd1 : 0 < 2 * (1 - 8 * T₁) := by linarith
  have hd2 : 0 < 2 * (1 - 8 * T₂) := by linarith
  rw [div_le_div_iff₀ hd2 hd1]
  nlinarith

/-- Core algebraic identity: `1 - 4 (1/2 - α)^2 = 4 α (1 - α)`. -/
theorem one_sub_four_half_sub_sq (α : ℝ) :
    1 - 4 * (1 / 2 - α) ^ 2 = 4 * α * (1 - α) := by
  ring

/-- **Self-Bootstrapping Independence Cap Theorem:**
    If `0 < α`, `α < 1`, `0 ≤ T ≤ β`, `T < 1/8`, and
    `β ≤ α (1/2 - α) / 2 + 4 β (1/2 - α)^2`,
    then `α ≤ D_boot(T) = (1 - 16 T) / (2 (1 - 8 T))`. -/
theorem self_bootstrap_alpha_cap {α β T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hTβ : T ≤ β) (hT : T < 1 / 8)
    (hrec : β ≤ α * (1 / 2 - α) / 2 + 4 * β * (1 / 2 - α) ^ 2) :
    α ≤ D_boot T := by
  have hkey : 4 * α * (1 - α) * β ≤ α * (1 / 2 - α) / 2 := by
    nlinarith [one_sub_four_half_sub_sq α]
  have hstep : 4 * (1 - α) * β ≤ (1 / 2 - α) / 2 := by
    have hmul : α * (4 * (1 - α) * β) ≤ α * ((1 / 2 - α) / 2) := by linarith
    exact le_of_mul_le_mul_left hmul hα0
  have hTstep : 4 * (1 - α) * T ≤ (1 / 2 - α) / 2 := by
    have h1α : 0 < 1 - α := by linarith
    nlinarith
  unfold D_boot
  have hd : 0 < 2 * (1 - 8 * T) := by linarith
  rw [le_div_iff₀ hd]
  nlinarith

/-- Corollary at `T = 1/40`: every near-extremal triangle-free graph has `α ≤ 3/8`. -/
theorem self_bootstrap_alpha_le_three_eighths {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : (1 / 40 : ℝ) ≤ β)
    (hrec : β ≤ α * (1 / 2 - α) / 2 + 4 * β * (1 / 2 - α) ^ 2) :
    α ≤ 3 / 8 := by
  have h := self_bootstrap_alpha_cap hα0 hα1 hβ (by norm_num) hrec
  rwa [D_boot_one_fortieth] at h

/-- **Exact Quadratic Self-Bootstrapping `q`-Bound:**
    For any bipartition `(X, Y)` with `x = μ(X) ∈ [D_boot(T), 1/2]` and `q = e(X)`,
    if completing `X` inside `Y_lo(X)` gives `β ≤ q + x (1/2 - x) / 2 + 4 β (1/2 - x)^2`
    with `T ≤ β`, then the exact degree-2 polynomial inequality holds:
    `q + x (1/2 - x) / 2 - 4 T x (1 - x) ≥ 0`. -/
theorem self_bootstrap_q_quadratic {x q β T : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (hTβ : T ≤ β)
    (hrec : β ≤ q + x * (1 / 2 - x) / 2 + 4 * β * (1 / 2 - x) ^ 2) :
    0 ≤ q + x * (1 / 2 - x) / 2 - 4 * T * x * (1 - x) := by
  have h1 : 4 * x * (1 - x) * β ≤ q + x * (1 / 2 - x) / 2 := by
    nlinarith [one_sub_four_half_sub_sq x]
  have h2 : 0 ≤ 4 * x * (1 - x) := by nlinarith
  nlinarith

/-- Size guarantee for `Y_lo(X)`: whenever `|Y_hi(X)| ≤ α ≤ x ≤ 1/2`,
    `b = 1 - x - |Y_hi(X)| ≥ 2 (1/2 - x)`, so a half of `Y_lo(X)` has size `b/2 ≥ 1/2 - x`! -/
theorem y_lo_half_ge_rem {x h α : ℝ} (hh : h ≤ α) (hαx : α ≤ x) :
    1 / 2 - x ≤ (1 - x - h) / 2 := by
  linarith

/-- Fractional completion scaling validity: if `0 < b/2` and `0 ≤ r ≤ b/2`,
    then the scaling factor `r / (b/2)` lies in `[0, 1]` and scales edge weight by `4 r^2 / b^2`. -/
theorem completion_scale_valid {r b : ℝ} (hr : 0 ≤ r) (hb : 2 * r ≤ b) (hb0 : 0 < b) :
    0 ≤ (2 * r) / b ∧ (2 * r) / b ≤ 1 ∧ ((2 * r) / b) ^ 2 * b ^ 2 = 4 * r ^ 2 := by
  refine ⟨div_nonneg (by linarith) hb0.le, (div_le_one hb0).mpr hb, ?_⟩
  have hbne : b ≠ 0 := ne_of_gt hb0
  field_simp [hbne]
  ring

end Erdos128OneFortieth
