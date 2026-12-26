module

public import Holsm.Network

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {d : G → Plane} {h n : G → Op E} {J r : ℝ} {Q : Op E} {x y : G}
variable {K t : ℝ}

lemma Grid.increase (a : Grid d J) (h : J ≤ K) : Grid d K := by
  have hj := a.jpos
  refine ⟨a.one.trans h,a.zero,a.neg,a.add,a.east,a.north,a.zone,?_,?_,?_⟩
  · intro x r hr
    exact (a.upper x r hr).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  · intro x r hr ht
    exact (div_le_div_of_nonneg_left (sq_nonneg r) hj h).trans (a.lower x r hr ht)
  · intro x r hr ht
    exact (div_le_div_of_nonneg_left (mul_nonneg (vol_pos _).le (sq_nonneg r)) hj h).trans
      (a.dual x r ((div_le_div_of_nonneg_right h (breadth_pos _).le).trans hr) ht)

lemma Micro.increase (a : Micro d h n J) (hk : J ≤ K) : Micro d h n K where
  grid := a.grid.increase hk
  herm := a.herm
  charge := a.charge
  bound i := (a.bound i).trans hk
  amount i := (a.amount i).trans hk
  disjoint i j he := a.disjoint i j (hk.trans_lt he)
  off i j he := a.off i j (hk.trans_lt he)
  abelian := a.abelian
  conserve := a.conserve
  integer := a.integer

lemma Realized.increase {s : Source} (a : Realized s J) (hk : J ≤ K) : Realized s K := by
  have hj := a.micro.grid.jpos
  obtain ⟨W,Z,he,hz,hc,hw,hf⟩ := a.cut
  have hl := side_pos s.G
  refine ⟨a.micro.increase hk,a.pos,a.unit,W,Z,he,hz,hc,
    hw.trans (mul_le_mul_of_nonneg_right hk hl.le),?_⟩
  intro i hi j h'
  apply hf i hi j
  refine h'.trans ?_
  have hK := hj.trans_le hk
  gcongr

/-- Frequency, wave vector at which the longitudinal response is sampled,
volume index, exact discrete momentum. -/
abbrev Readout (s : ℕ → Source) := ℝ → Plane → (i : ℕ) → AddChar (s i).G ℂ → ℝ

def infrared (s : ℕ → Source) (W : Readout s) : Prop :=
  ∃ K > (0:ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : Plane, v = axis ∨ v = north →
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ η > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) η, ∀ᶠ i in atTop,
      let S := mesh (s i).d (t • v) δ
      let w := ∑ p ∈ S, W r (t • v) i p
      w ≤ S.card * (K*r*t^2) ∧ (v = axis → S.card * (r/K*t^2) ≤ w)

/-- The coefficient F is the zero-wave-vector longitudinal response at
positive imaginary frequency. The inner limits allow shrinking momentum
averages. In particular there need be no convergence in individual bins. -/
def matsubaraLimit (s : ℕ → Source) (W : Readout s) (F : ℝ → Plane → ℝ) :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : Plane, v = axis ∨ v = north →
    ∀ ε > (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      let S := mesh (s i).d (t • v) δ
      |(∑ p ∈ S, W r (t • v) i p) - S.card * (F r v*t^2)| ≤ S.card * (ε*t^2)

/-- Infrared optical input in the Matsubara normalization. Only the two axes
are needed for the upper bound, and one for the lower. -/
def BM34 (s : ℕ → Source) (W : Readout s) :=
  ∃ F, matsubaraLimit s W F ∧ ∃ K > (0:ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
    r/K ≤ F r axis ∧ F r axis ≤ K*r ∧ F r north ≤ K*r

def cellResponse {s : ℕ → Source} (m : ∀ i, Realized (s i) J) : Readout s :=
  fun r _ i p => response (m i).pos.1 r (four p (s i).probe) (s i).Ω

variable {s : ℕ → Source} {W : Readout s}

lemma BM34.infrared (h : BM34 s W) : Holsm.infrared s W := by
  obtain ⟨F,hl,K,hk,hb⟩ := h
  refine ⟨K+2*K,by positivity,?_⟩
  filter_upwards [hl,hb,self_mem_nhdsWithin] with r hr hb' hp
  change 0 < r at hp
  intro v hv
  let ε := min (K*r) (r/(2*K))
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [hr v hv ε he] with t ht
  intro η hη
  obtain ⟨δ,hδ,hd⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc (0:ℝ) η from
    Ioc_mem_nhdsGT hη).and ht).exists
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd] with i hi
  have hu : F r v ≤ K*r := hv.elim (fun h => h.symm ▸ hb'.2.1) (fun h => h.symm ▸ hb'.2.2)
  let S := mesh (s i).d (t • v) δ
  let Y := ∑ p ∈ S, W r (t • v) i p
  have hi' : |Y-S.card*(F r v*t^2)| ≤ S.card*(ε*t^2) := hi
  constructor
  · have hh : F r v + ε ≤ (K+2*K)*r := by
      linarith [show ε ≤ K*r from min_le_left _ _,mul_pos hk hp]
    change Y ≤ S.card*((K+2*K)*r*t^2)
    linear_combination (abs_le.mp hi').2 + S.card*t^2*hh
  intro hx
  have hh : r/(K+2*K)+ε ≤ F r v := by
    rw [hx]
    refine le_trans ?_ hb'.1
    have hu := div_le_div_of_nonneg_left hp.le (by positivity : 0 < 2*K)
      (by linarith : 2*K ≤ K+2*K)
    exact (add_le_add hu (show ε ≤ r/(2*K) from min_le_right ..)).trans_eq (by ring)
  change S.card*(r/(K+2*K)*t^2) ≤ Y
  linear_combination (abs_le.mp hi').1 + S.card*t^2*hh

end Holsm
