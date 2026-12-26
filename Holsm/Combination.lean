module

public import Holsm.Subdivision

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}

variable {J K γ c ρ : ℝ} {w : Band (loss J)} {u : N.Modes} {z : Plane}

lemma value_growth (hU : (U : Filter ℕ) ≤ atTop)
    (hr : r ∈ Ioc (0:ℝ) 1) (w : Band (loss J)) (hv : N.Cold U v)
    (hx : 0 < N.value U J γ r v) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in (U : Filter ℕ), b ≤ ‖v i‖^2 := by
  let F := minor (loss J)
  have hf : finiteTime (fun z => (F z:ℂ)) := minor_time _
  obtain ⟨B,D,hB,hb⟩ := op_bounds (N:=N) hr w hf
  obtain ⟨p,hp⟩ := N.mode_exists hU (center γ r)
  have ht := (op_tend hv.bound hf hr.1 hp).add (op_tend hv.bound hf hr.1 hp.neg)
  let t := N.value U J γ r v
  have ht' : 0 < t := hx
  refine ⟨(t/2)/(2*B),by positivity,?_⟩
  filter_upwards [ht.eventually (le_mem_nhds (show t/2 < _ from half_lt_self ht'))] with i hi
  rw [div_le_iff₀' (by positivity)]
  have he (q : N.Modes) : energy (N.op F r q i) (v i) ≤ B * ‖v i‖^2 :=
    (le_abs_self _).trans ((energy_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb p q i).1 (sq_nonneg _)))
  exact hi.trans ((add_le_add (he p) (he (-p))).trans_eq (by ring))

namespace Screen

variable {d ε : ℝ} {b : Band ε}

def joint (s : Screen N r b d) (p q u : N.Modes) : N.Family :=
  fun i => s.keep u i * (s.keep q i * s.keep p i)

lemma mass (a : N.Scales J K γ c ρ)
    (s : Screen N r w (threshold c r)) (hU : (U : Filter ℕ) ≤ atTop) (hr : ratio J * r ≤ 1)
    (hp : N.ToPoint U p x) (hq : N.ToPoint U q y) (hu : N.ToPoint U u z)
    (hx : nearby γ r ρ x) (hy : nearby γ r ρ y) (hz : nearby γ r ρ z) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in (U : Filter ℕ), b ≤ ‖s.joint p q u i (N.omega i)‖^2 := by
  obtain ⟨hp',hp''⟩ := s.progress a hU (N.part_omega hU r) hp hx
  obtain ⟨hq',hq''⟩ := s.progress a hU hp' hq hy
  obtain ⟨hu',hu''⟩ := s.progress a hU hq' hu hz
  apply value_growth hU s.hr w hu'.toCold
  have hh : 32*c*r^3 ≤ N.value U J γ r N.omega := a.signal_low hU s.hr.1 hr
  have hc := a.cal.cpos
  have hr' := s.hr.1
  have ht : 0 < 20*c*r^3 := by positivity
  exact lt_of_lt_of_le ht (by linear_combination hp'' + hq'' + hu'' + hh)

end Screen
end BulkNet

end Holsm
