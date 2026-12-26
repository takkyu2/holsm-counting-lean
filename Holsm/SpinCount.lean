module

public import Holsm.SpinTorus
public import Holsm.PlaneLimit
public import Holsm.PhysicalTile
public import Holsm.Medium

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {r : Representation σ F} {D : ℝ} [Nonempty σ]

omit [Nonempty σ] in
lemma large_regular (a : Bounds A J) (hd : 0 < D) (hd' : D ≤ J)
    (hn : NoWrap p.q (side p.G/D)) {B u : ℝ} (hu : u ≤ 1)
    (hl : max B (64*J*J) ≤ side p.G*u) :
    Regular A p J ∧ 64*J ≤ side p.G/J := by
  have he := (le_max_right _ _).trans (hl.trans (mul_le_of_le_one_right (side_pos _).le hu))
  have ht := (le_div_iff₀ a.pos).mpr he
  exact ⟨⟨a,hn.mono (div_le_div_of_nonneg_left (side_pos _).le hd hd'),by linarith [a.pos]⟩,ht⟩

lemma physical_agreement (e : Exhaustion A J M) (h : r.minimum A) (hb : r.metallic A)
    (a : Regular A p J) (hl : 64*J ≤ side p.G/J) :
    (e.medium h hb).compatibleBox a.room.box M :=
  fits_all r e a hl

lemma Torus.pressure_gain (X : Torus A) {a : Room A X.p J} (b : a.box.Physical M)
    {T : ℝ} (ht : 0 < T) : X.pressure T - X.pressure 0 = Box.pressureGain b T := by
  rw [X.pressure_eq b ht,pressure,ite_eq_left rfl,X.bottom a]
  exact pressure_shift b _ ht

/-- Extensive logarithmic state count in terms of one translated interaction, one invariant
density minimizer, and arbitrary periodic identifications of bounded shape.
The constants do not select a subsequence or a torus ground state. -/
theorem count (h : r.minimum A) (hb : r.metallic A) (hd : 0 < D) :
    ∃ a c B u₀ : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ 0 < c ∧ 0 < B ∧ 0 < u₀ ∧
      ∀ X : Torus A, NoWrap X.p.q (side X.p.G/D) → ∀ u ∈ Ioc (0:ℝ) u₀, B ≤ side X.p.G*u →
        ∃ q : ℤ, c*vol X.p.G*u^((3:ℝ)/4) ≤
          Real.log (X.count q (a*u*vol X.p.G) (u*vol X.p.G)) := by
  obtain ⟨J,hJ,hg⟩ := bounds_exist A D
  obtain ⟨M,hM⟩ := hg.controls
  obtain ⟨e⟩ := hM.exhaustion
  obtain ⟨a,c,B,u₀,ha,hc,hB,hu₀,he⟩ := uniform_count (e.medium h hb) hM.pos
  refine ⟨a,c,max B (64*J*J),min u₀ 1,ha,hc,lt_max_of_lt_left hB,lt_min hu₀ zero_lt_one,?_⟩
  intro X hn u hu hl
  obtain ⟨b,hb'⟩ := large_regular hg hd hJ hn (hu.2.trans (min_le_right ..)) hl
  obtain ⟨q,hq⟩ := he b.room.box (hM.finite b) (physical_agreement e h hb b hb') u
    ⟨hu.1,hu.2.trans (min_le_left ..)⟩ ((le_max_left ..).trans hl)
  exact ⟨q,by rw [X.count_eq b.room]; exact hq⟩

theorem finite_pressure (h : r.minimum A) (hb : r.metallic A) (hd : 0 < D) :
    ∃ c B T₀ : ℝ, 0 < c ∧ 0 < B ∧ 0 < T₀ ∧
      ∀ X : Torus A, NoWrap X.p.q (side X.p.G/D) → ∀ T ∈ Ioc (0:ℝ) T₀, B ≤ side X.p.G*T^4 →
        c*T^4 ≤ X.pressure T - X.pressure 0 := by
  obtain ⟨J,hJ,hg⟩ := bounds_exist A D
  obtain ⟨M,hM⟩ := hg.controls
  obtain ⟨e⟩ := hM.exhaustion
  obtain ⟨c,B,T₀,hc,hB,hT₀,he⟩ := uniform_finite (e.medium h hb) hM.pos
  refine ⟨c,max B (64*J*J),min T₀ 1,hc,lt_max_of_lt_left hB,lt_min hT₀ zero_lt_one,?_⟩
  intro X hn T hT hl
  obtain ⟨b,hb'⟩ := large_regular hg hd hJ hn
    (pow_le_one₀ hT.1.le (hT.2.trans (min_le_right ..))) hl
  rw [X.pressure_gain (hM.finite b) hT.1]
  exact he b.room.box (hM.finite b) (physical_agreement e h hb b hb') T
    ⟨hT.1,hT.2.trans (min_le_left ..)⟩ ((le_max_left ..).trans hl)

end Spin

end Holsm
