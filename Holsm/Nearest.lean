module

public import Holsm.Growing

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

/-! A cut of a tilted torus with a small boundary.
The shortest representatives used for the metric can have arbitrary ties.
For cutting we choose Euclidean nearest representatives separately and
use a common lexicographic tie rule. -/

def quadraticRadius (u : Site) : ℝ := (u.1:ℝ)^2 + (u.2:ℝ)^2

def rankSite (u : Site) : ℝ ×ₗ ℤ ×ₗ ℤ :=
  toLex (quadraticRadius u,toLex u)

lemma rank_le {u v : Site} : rankSite u ≤ rankSite v ↔
    quadraticRadius u < quadraticRadius v ∨
    quadraticRadius u = quadraticRadius v ∧ (u.1 < v.1 ∨ u.1 = v.1 ∧ u.2 ≤ v.2) := by
  simp only [rankSite,Prod.Lex.toLex_le_toLex]

lemma ranked_norm {u v : Site} (h : rankSite u ≤ rankSite v) :
    ‖xy u‖ ≤ 2*‖xy v‖ := by
  have low (z : Site) : ‖xy z‖^2 ≤ quadraticRadius z := by
    simp only [xy,Prod.norm_def,Real.norm_eq_abs,quadraticRadius]
    rcases le_total |(z.1:ℝ)| |(z.2:ℝ)| with a|a
    · rw [max_eq_right a,sq_abs]; linarith [sq_nonneg (z.1:ℝ)]
    · rw [max_eq_left a,sq_abs]; linarith [sq_nonneg (z.2:ℝ)]
  have high (z : Site) : quadraticRadius z ≤ 2*‖xy z‖^2 := by
    have h₁ : |(z.1:ℝ)| ≤ ‖xy z‖ := le_max_left _ _
    have h₂ : |(z.2:ℝ)| ≤ ‖xy z‖ := le_max_right _ _
    unfold quadraticRadius
    nlinarith [sq_le_sq.mpr (h₁.trans (le_abs_self _)),sq_le_sq.mpr (h₂.trans (le_abs_self _))]
  have h₀ : quadraticRadius u ≤ quadraticRadius v :=
    (rank_le.mp h).elim LT.lt.le fun he => he.1.le
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [low u,high v]

structure Nearest {G : Type} [AddCommGroup G] (q : Site →+ G) (l : G → Site) : Prop where
  section' : ∀ i, q (l i) = i
  best : ∀ u, rankSite (l (q u)) ≤ rankSite u

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l l' : G → Site} {x : G} {u v w : Site} {R D : ℝ}

omit [Fintype G] in
theorem nearest_exists (h : Function.Surjective q) : ∃ l, Nearest q l := by
  classical
  have hx (i : G) : ∃ u, q u = i ∧ ∀ v, q v = i → rankSite u ≤ rankSite v := by
    obtain ⟨z,hz⟩ := h i
    let t := (squareZ (2*‖xy z‖)).filter fun u => q u = i
    have hm : z ∈ t := Finset.mem_filter.mpr
      ⟨mem_square.mpr (by linarith [norm_nonneg (xy z)]),hz⟩
    obtain ⟨u,hu,hh⟩ := Finset.exists_min_image t rankSite ⟨z,hm⟩
    refine ⟨u,(Finset.mem_filter.mp hu).2,fun v hv => ?_⟩
    rcases le_total (rankSite v) (rankSite z) with h'|h'
    · exact hh v (Finset.mem_filter.mpr ⟨mem_square.mpr (ranked_norm h'),hv⟩)
    · exact (hh _ hm).trans h'
  choose l hs h' using hx
  exact ⟨l,hs,fun u => h' _ _ rfl⟩

def region (l : G → Site) : Finset Site := Finset.univ.image l

namespace Nearest

lemma norm_le (a : Nearest q l) (s : Shortest q l') (x : G) :
    ‖xy (l x)‖ ≤ 2*‖disp l'‖ := by
  have h := ranked_norm (a.best (l' x))
  rw [s.section'] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (disp l') x) zero_le_two)

omit [Fintype G] in
lemma unique (a : Nearest q l) (hn : NoWrap q R) (hu : 3*‖xy u‖ < R) :
    l (q u) = u :=
  hn.injective (a.section' _) (by linarith [ranked_norm (a.best u)])

omit [Fintype G] in
lemma zero (a : Nearest q l) : l 0 = 0 := by
  have h := ranked_norm (a.best 0)
  rw [map_zero,xy_zero,norm_zero,mul_zero] at h
  exact xy_injective ((norm_eq_zero.mp (le_antisymm h (norm_nonneg _))).trans xy_zero.symm)

lemma mem (a : Nearest q l) : u ∈ region l ↔ l (q u) = u := by
  simp only [region,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨by rintro ⟨i,rfl⟩; rw [a.section'],fun he => ⟨_,he⟩⟩

lemma owns (a : Nearest q l) (i : G) : l i ∈ region l := a.mem.mpr (by rw [a.section'])

lemma card (a : Nearest q l) : ((region l).card:ℝ) = vol G := by
  have hi : Function.Injective l := Function.LeftInverse.injective a.section'
  rw [region,Finset.card_image_of_injective _ hi,Finset.card_univ,vol]

lemma criterion (a : Nearest q l) :
    u ∈ region l ↔ ∀ z : Site, q z = 0 → rankSite u ≤ rankSite (u+z) := by
  constructor
  · intro hu z hz
    have h := a.best (u+z)
    rwa [map_add,hz,add_zero,a.mem.mp hu] at h
  · intro h
    have hh := h (l (q u)-u) (by rw [map_sub,a.section',sub_self])
    rw [add_sub_cancel] at hh
    have he := le_antisymm (a.best u) hh
    exact a.mem.mpr (congrArg (fun z : ℝ ×ₗ ℤ ×ₗ ℤ => ofLex (ofLex z).2) he)

end Nearest

end Holsm
