module

public import Holsm.Placement

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}

/-- Test periods of side n+1. These also supply finite colorings of the plane. -/
def square (n : ℕ) : Period where
  G := ZMod (n+1) × ZMod (n+1)
  q := {
    toFun u := (u.1,u.2)
    map_zero' := by simp
    map_add' := by intros; simp }
  surj := by
    rintro ⟨x,y⟩
    obtain ⟨i,hi⟩ := ZMod.intCast_surjective x
    obtain ⟨j,hj⟩ := ZMod.intCast_surjective y
    exact ⟨(i,j),Prod.ext hi hj⟩

lemma square_size (n : ℕ) : side (square n).G = n+1 := by
  change Real.sqrt (Fintype.card (ZMod (n+1) × ZMod (n+1)) : ℝ) = _
  rw [Fintype.card_prod,ZMod.card,← sq,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Real.sqrt_sq (by positivity)]

lemma square_space (n : ℕ) : NoWrap (square n).q ((n:ℝ)+1) := by
  intro u h hu
  have hd (z : ℤ) (hz : (z:ZMod (n+1)) = 0) (hne : z ≠ 0) : n+1 ≤ z.natAbs := by
    have he := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd z (n+1)).mp hz)
    rw [Int.natAbs_natCast] at he
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) he
  rw [← span_size,← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.cast_le]
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := fun hy => hu (Prod.ext hx hy)
    exact le_max_of_le_right (hd _ (congrArg Prod.snd h) hy)
  · exact le_max_of_le_left (hd _ (congrArg Prod.fst h) hx)

theorem period_injective (S : Finset Site) : ∃ p : Period, Set.InjOn p.q ↑S := by
  let n := 2*S.sup spanSize
  have he (u : Site) (hu : u ∈ S) : ‖xy u‖ ≤ ((S.sup spanSize:ℕ):ℝ) := by
    rw [← span_size,Nat.cast_le]
    exact Finset.le_sup hu
  refine ⟨square n,fun u hu v hv h => (square_space n).injective h ?_⟩
  unfold n
  push_cast
  linarith [he u hu,he v hv]

lemma squares (h : Bounds A J) :
    ∃ P : ℕ → Period, (∀ i, Regular A (P i) J) ∧ Tendsto (fun i => side (P i).G) atTop atTop := by
  obtain ⟨n,hn⟩ := exists_nat_gt (8*J*J)
  have hj := h.pos
  refine ⟨fun i => square (n+i),fun i => ⟨h,?_,?_⟩,?_⟩
  · rw [square_size]
    exact (square_space _).mono (div_le_self (by positivity) h.one)
  · rw [square_size,le_div_iff₀ hj,Nat.cast_add]
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  · simp only [square_size,Nat.cast_add]
    exact tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ))
      (fun _ => by linarith [Nat.cast_nonneg (α:=ℝ) n]) tendsto_natCast_atTop_atTop

end Spin

end Holsm
