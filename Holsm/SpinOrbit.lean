module

public import Holsm.SpinSymmetry
public import Holsm.TorusOrbit

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open Module

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}

namespace Torus

variable (X : Torus A) (N : ℤ)

lemma term_herm : ∀ i, star (X.localTerm N i) = X.localTerm N i := by
  intro i
  rw [localTerm,← slice_star,interaction,← map_star,A.herm]

lemma orbital_herm (a : ι) (i : X.p.G) : star (X.orbital N a i) = X.orbital N a i := by
  rw [orbital,← slice_star,charge_star]

lemma term_bound (a : Room A X.p J) (i : X.p.G) : ‖X.localTerm N i‖ ≤ J :=
  (slice_norm _ _).trans (a.bound i)

lemma orbital_bound (a : Room A X.p J) (k : ι) (i : X.p.G) : ‖X.orbital N k i‖ ≤ J :=
  (slice_norm _ _).trans ((phi_norm _ _).trans (a.size.amount k))

lemma disjoint (a : Room A X.p J) (i j : X.p.G) (h : 2*J < sep X.p.d i j) :
    Commute (X.localTerm N i) (X.localTerm N j) :=
  slice_comm (a.disjoint i j h) (X.Q_term a i) (X.Q_term a j) N

lemma off (a : Room A X.p J) (k : ι) (i j : X.p.G) (h : J < sep X.p.d i j) :
    Commute (X.localTerm N i) (X.orbital N k j) :=
  slice_comm (a.off k i j h) (X.Q_term a i) (X.Q_atom k j) N

lemma fixed (a : Regular A X.p J) :
    FixedTorus X.p.q (X.T N) (X.localTerm N) (X.charge N) N (2*J+J^2) := by
  have hj := a.size.pos
  have hh : 2*J ≤ 2*J+J^2 := by linarith [sq_nonneg J]
  have ht : J ≤ 2*J+J^2 := by linarith
  refine ⟨X.p.surj,a.space.mono (div_le_div_of_nonneg_left (side_pos _).le hj ht),X.translation N,
    X.homogeneous a.room N,?_,X.term_herm N,?_,fun i => (X.term_bound N a.room i).trans ht,
    ?_,?_,?_,?_,X.Q_eq N⟩
  · intro z i
    simp only [charge,Finset.mul_sum,Finset.sum_mul,X.covariance]
  · intro i
    simp only [charge,star_sum,X.orbital_herm]
  · intro i
    refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ J
      (fun k _ => X.orbital_bound N a.room k i)).trans ?_)
    rw [nsmul_eq_mul,Finset.card_univ]
    nlinarith [a.size.atoms]
  · intro i j h
    have he : 2*J+J^2 < sep X.p.d i j := h _ (X.p.shortest.section' _)
    exact ⟨X.disjoint N a.room i j (hh.trans_lt he),
      Commute.sum_right _ _ _ fun k _ => X.off N a.room k i j (ht.trans_lt he)⟩
  · exact fun i j => Commute.sum_left _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ =>
      X.orbital_comm N k l i j
  · exact fun i => integral_sum (n:=fun k => X.orbital N k i) (fun k => X.orbital_rot N k i)
      (fun k l => X.orbital_comm N k l i i)

end Torus

lemma null_orbit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [AddCommGroup G] [Fintype G] [Subsingleton E] (H : Op E) (T : G → Op E) (N : ℤ) (I : Set ℝ) :
    OrbitLaw H T N I := by
  have he (W : Submodule ℂ E) : finrank ℂ W = 0 := finrank_zero_of_subsingleton
  simp [OrbitLaw,countAt,he]

/-- Rank-free momentum orbit law for the tensor-power model including empty or full sectors.
All cut positions and integer charges share the constants. -/
theorem orbit (A : Model σ ι) {D : ℝ} (hd : 0 < D) :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧
    ∀ (X : Torus A) (N : ℤ), NoWrap X.p.q (side X.p.G/D) → L₀ ≤ side X.p.G →
      let g := C * Real.log (side X.p.G)/side X.p.G
      ∀ b, vacant (X.sectorH N) b g → OrbitLaw (X.sectorH N) (X.T N) N (Iic b) ∧
        ∀ a ≤ b, vacant (X.sectorH N) a g → OrbitLaw (X.sectorH N) (X.T N) N (Ioc a b) := by
  obtain ⟨J,hJ,h⟩ := bounds_exist A D
  have hj := h.pos
  obtain ⟨C,L,hC,hL,he⟩ := torus_orbit (2*J+J^2) (by positivity)
  refine ⟨C,max L (8*J*J),hC,lt_max_of_lt_left hL,?_⟩
  intro X N hn hl
  have a : Regular A X.p J := ⟨h,hn.mono (div_le_div_of_nonneg_left (side_pos _).le hd hJ),
    (le_div_iff₀ hj).mpr ((le_max_right ..).trans hl)⟩
  rcases subsingleton_or_nontrivial (X.space N) with hs | ht
  · exact fun _ _ => ⟨null_orbit ..,fun _ _ _ => null_orbit ..⟩
  have ho := he (X.fixed N a) ((le_max_left ..).trans hl)
  rw [X.H_eq N] at ho
  exact ho

end Spin

end Holsm
