module

public import Holsm.Cubic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Metric

namespace Holsm

variable {ι : Type*} {U : Ultrafilter ι}
variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]

def tendU {Y : Type*} [TopologicalSpace Y] (U : Ultrafilter ι) (f : ι → Y) (y : Y) :=
  Tendsto f (U : Filter ι) (𝓝 y)

def ul {Y : Type*} [TopologicalSpace Y] [Nonempty Y] (U : Ultrafilter ι) (f : ι → Y) :=
  limUnder (U : Filter ι) f

lemma ul_tend {f : ι → X} {M : ℝ} (h : ∀ᶠ i in (U : Filter ι), ‖f i‖ ≤ M) :
    Tendsto f (U : Filter ι) (𝓝 (ul U f)) := by
  have hm : (↑(U.map f) : Filter X) ≤ 𝓟 (closedBall (0:X) M) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact h.mono fun i hi => by simpa using hi
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:X) M).ultrafilter_le_nhds _ hm
  exact tendsto_nhds_limUnder ⟨x,hx⟩

lemma ul_const {Y : Type*} [TopologicalSpace Y] [Nonempty Y] [T2Space Y]
    {f : ι → Y} {y : Y} (h : Tendsto f (U : Filter ι) (𝓝 y)) : ul U f = y :=
  h.limUnder_eq

lemma ultra_eventual {l : Filter ι} {p : ι → Prop}
    (h : ∀ V : Ultrafilter ι, (V : Filter ι) ≤ l → ∀ᶠ i in (V : Filter ι), p i) :
    ∀ᶠ i in l, p i := by
  by_contra hh
  have hb : (l ⊓ 𝓟 {i | ¬p i}).NeBot :=
    frequently_iff_neBot.mp (show ∃ᶠ i in l, ¬p i from by simpa using hh)
  obtain ⟨V,hV⟩ := Ultrafilter.exists_le (l ⊓ 𝓟 {i | ¬p i})
  have ht := h V (hV.trans inf_le_left)
  have hn : ∀ᶠ i in (V : Filter ι), ¬p i := le_principal_iff.mp (hV.trans inf_le_right)
  exact (ht.and hn).exists.elim fun _ hh => hh.2 hh.1

variable {F : ι → ℂ → ℂ} {M : ℝ}

lemma disk_slope {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖g z‖ ≤ M)
    {x y : ℂ} (hx : ‖x‖ ≤ 3/2) (hy : ‖y-x‖ ≤ 1/2) :
    ‖g y - g x‖ ≤ 4*M * ‖y-x‖ := by
  let f := fun z : ℂ => g (z+x)
  have hh : Differentiable ℂ f := by unfold f; fun_prop
  have hb' (z : ℂ) (hz : ‖z‖ ≤ 1/2) : ‖f z‖ ≤ M :=
    hb _ ((norm_add_le ..).trans (by linarith))
  simpa only [f,sub_add_cancel,zero_add,show (2*M)/(1/2) = 4*M by ring] using
    disk_move hh.differentiableOn (by norm_num) hb' hy

lemma ul_holo (U : Ultrafilter ι) (hm : 0 < M)
    (hF : ∀ i, Differentiable ℂ (F i))
    (hB : ∀ i z, ‖z‖ ≤ 2 → ‖F i z‖ ≤ M) :
    DifferentiableOn ℂ (fun z => ul U (fun i => F i z)) (closedBall 0 1) := by
  let g := fun z => ul U (fun i => F i z)
  have ht (z : ℂ) (hz : ‖z‖ ≤ 2) :
      Tendsto (fun i => F i z) (U : Filter ι) (𝓝 (g z)) :=
    ul_tend (Eventually.of_forall fun i => hB i z hz)
  have hu : TendstoLocallyUniformlyOn F g (U : Filter ι) (ball 0 (3/2)) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    rw [mem_ball,dist_zero_right] at hx
    let δ := min (1/2) (ε/(16*M))
    have hd : 0 < δ := by unfold δ; positivity
    refine ⟨ball x δ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hd),?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (ht x (by linarith)) (ε/2) (by positivity)]
      with i hi
    intro y hy
    rw [mem_ball,dist_eq_norm_sub] at hy
    have hy' : ‖y-x‖ ≤ 1/2 := hy.le.trans (min_le_left ..)
    have hz : ‖y‖ ≤ 2 := by linarith [norm_sub_norm_le y x]
    have hl (j : ι) := disk_slope (hF j) (hB j) hx.le hy'
    have hl' : ‖g y - g x‖ ≤ 4*M*‖y-x‖ :=
      le_of_tendsto ((ht y hz).sub (ht x (by linarith))).norm (Eventually.of_forall hl)
    have hs := (lt_div_iff₀ (by positivity : 0 < 16*M)).mp (hy.trans_le (min_le_right ..))
    rw [dist_eq_norm_sub] at hi ⊢
    refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (g x) _) ?_
    have ha := norm_sub_le_norm_sub_add_norm_sub (g x) (F i x) (F i y)
    rw [norm_sub_rev (g x) (F i x),norm_sub_rev (F i x) (F i y)] at ha
    linarith [hl i]
  exact (hu.differentiableOn (Eventually.of_forall fun i => (hF i).differentiableOn)
    isOpen_ball).mono (closedBall_subset_ball (by norm_num))
end Holsm
