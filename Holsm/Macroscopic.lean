module

public import Holsm.Directions

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

lemma LineControl.inc {S : Response} {J K : ℝ} (h : LineControl S J) (hle : J ≤ K) :
    LineControl S K := by
  intro r hr p v hv
  obtain ⟨f,hf,hb,he⟩ := h r hr p v hv
  refine ⟨f,hf,?_,he⟩
  intro z hz
  have hp := hr.1
  refine (hb _ hz).trans ?_
  gcongr

namespace BulkNet



lemma optical_net (N : BulkNet) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      Optical (N.signal U) J := by
  obtain ⟨T,C,ht,hc,hf⟩ := major_ft
  let J := max (17*N.J) (bandwidth N.J T C)
  have hj : 17*N.J ≤ J := le_max_left _ _
  have ha := N.jone
  have hj' : 1 ≤ J := by linarith
  have hp := N.jpos
  refine ⟨J,hj',?_⟩
  intro U hU
  have hv := N.cold_omega hU
  refine ⟨hj',(field_control U hv.bound (F:=maj) hf ht hc).inc (le_max_right _ _),
    fun _ hr => hv.nonneg hU hr.1,fun _ hr => N.signal_even hU hr.1,
    fun _ _ hr hs _ => N.signal_mono hU hr hs,?_,?_⟩
  · intro r hr x hx
    filter_upwards [N.all_dirs hU hr x hx] with t ht
    have hr' := hr.1
    exact ht.trans (by gcongr)
  · intro r hr
    filter_upwards [axis_bound (N:=N) hU hr (Or.inl rfl)] with t ht
    have hr' := hr.1
    have hj'' : 4*N.J ≤ J := by linarith
    exact le_trans (by gcongr) (ht.2 rfl)

structure Scales (N : BulkNet) (J K γ c ρ : ℝ) : Prop where
  cal : Calibration J K γ c ρ
  opt : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → Optical (N.signal U) J
  ext : ∀ (U : Ultrafilter ℕ) (v : N.Vector), (∀ i, ‖v i‖ ≤ 1) →
    LineControl (N.field U v (minor (loss J))) K

theorem common_scales (N : BulkNet) : ∃ J K γ c ρ, N.Scales J K γ c ρ := by
  obtain ⟨J,hj,hs⟩ := N.optical_net
  obtain ⟨T,C,ht,hc,hf⟩ := minor_time (loss J)
  obtain ⟨γ,c,ρ,ha⟩ := calibrated hj (bandwidth_one N.jpos ht hc)
  exact ⟨_,_,_,_,_,ha,hs,fun U v hv => field_control U hv hf ht hc⟩

variable {N : BulkNet} {U : Ultrafilter ℕ} {J K γ c ρ r : ℝ}

abbrev signField (N : BulkNet) (U : Ultrafilter ℕ) (J : ℝ) := N.field U N.omega (minor (loss J))

lemma Scales.dom (a : N.Scales J K γ c ρ) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : r ∈ Ioc (0:ℝ) 1) :
    Dom (N.signal U) (N.signField U J) J K r := by
  refine ⟨a.opt _ hU,hr,a.cal.big,a.ext U N.omega (fun i => (N.valid i).unit.le) _ hr,?_⟩
  obtain ⟨_,hl,hu,_⟩ := ratio_spec a.cal.one
  exact (N.cold_omega hU).abs hU hr.1 hl hu

lemma Scales.anchor (a : N.Scales J K γ c ρ) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : 0 < r) (q : Plane) :
    shoulder (N.signal U) (ratio J) r q ≤ N.signField U J r q + N.signField U J r (-q) := by
  have hm := (ratio_spec a.cal.one).1
  have hm' : 0 < ratio J := by linarith
  have hv := N.cold_omega hU
  have hF : finiteTime (fun z => (minor (loss J) z:ℂ)) := minor_time _
  have hc := hv.impact hr major_ft
  have hd := hv.impact (div_pos hr hm') major_ft
  have he := hv.impact (mul_pos hm' hr) major_ft
  have ht := hv.impact hr hF
  obtain ⟨p,hp,hs,hs'⟩ := (hc.add (hd.add he)).two (ht.add ht.minus) hU q
  obtain ⟨h₁,h'⟩ := hc.separate (p:=p) (hd.add he) hs
  obtain ⟨h₂,h₃⟩ := hd.separate (p:=p) he h'
  obtain ⟨h₄,h₅⟩ := ht.separate (p:=p) ht.minus hs'
  have hl := hv.tend major_ft hr hp h₁
  have hl' := hv.tend major_ft (div_pos hr hm') hp h₂
  have hh := hv.tend major_ft (mul_pos hm' hr) hp h₃
  have hu := hv.tend hF hr hp h₄
  have hu' := hv.tend hF hr hp.neg h₅
  refine le_of_tendsto_of_tendsto
    ((hl.sub ((hl'.add (hh.div_const (ratio J^2))).const_mul 64)).const_mul (floorCoeff (ratio J)))
    (hu.add hu') (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [← density_star]
  exact sample_diff (N.valid i).pos hr hm rfl _ _

lemma Scales.signal_low (a : N.Scales J K γ c ρ) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : 0 < r) (hu : ratio J*r ≤ 1) : 32*c*r^3 ≤ coreValue (N.signField U J) γ r :=
  (a.cal.anchor (a.opt _ hU) hr hu).trans (a.anchor hU hr _)

lemma Scales.good (a : N.Scales J K γ c ρ) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : 0 < r) (hu : ratio J*r ≤ 1)
    {q : Plane} (hq : ‖q-center γ r‖ ≤ ρ*r ∨ ‖q-(-center γ r)‖ ≤ ρ*r) :
    14*c*r^3 ≤ N.signField U J r q :=
  a.cal.pocket (a.dom hU ⟨hr,by nlinarith [(ratio_spec a.cal.one).1]⟩) hu (a.anchor hU hr _) hq

end BulkNet

end Holsm
