import Mathlib

/-!
# Infinite weighted sumsets in finite colourings and dense sets
## Theorem 1.1 (BLMS manuscript)

A self-contained proof of the finite-colouring theorem.  Adapted from the
earlier WeightedSumsets_Complete.lean.  The final theorem BLMS.theorem_1_1
states the conclusion directly, without an auxiliary hypothesis. Positive
integers are naturals with explicit positivity conditions. The value of
the colouring at zero is irrelevant. This approach uses ultrafilter
factorisation instead of the ergodic proof in Section 3 of the paper.
-/

/-! ## Core -/

open Filter MeasureTheory
open scoped Classical
noncomputable section
namespace Weighted

abbrev Graph := ℕ → ℕ → Prop
abbrev Labels (k : ℕ) := ℕ → ℕ → Fin k

structure Admissible (D : Finset ℕ) (E : Graph) : Prop where
  pos : ∀ d ∈ D, 0 < d
  inside : ∀ {e f}, E e f → e ∈ D ∧ f ∈ D ∧ e < f
  unique : ∀ {e f g l}, E e f → E g l → f * g = l * e → e = g ∧ f = l

/-- Start vertex, current vertex, actual sum, index of last argument. -/
inductive Path (D : Finset ℕ) (E : Graph) (h : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | start {d i} (hd : d ∈ D) : Path D E h d d (d * h i) i
  | step {d e x i f j} (p : Path D E h d e x i) (edge : E e f) (lt : j < i) :
      Path D E h d f (x + (f-e) * h j) j

variable {k : ℕ}

def Reads (χ : ℕ → Fin k) (K : Labels k) (D : Finset ℕ) (E : Graph) (h : ℕ → ℕ) :=
  ∀ {d f x i}, Path D E h d f x i → χ x = K f d

def Realizes (χ : ℕ → Fin k) (K : Labels k) (D : Finset ℕ) (E : Graph) :=
  ∃ h : ℕ → ℕ, StrictMono h ∧ (∀ i, 0 < h i) ∧ Reads χ K D E h

def Valid (χ : ℕ → Fin k) (K : Labels k) :=
  ∀ D E, Admissible D E → Realizes χ K D E

structure CommonLaw (χ : ℕ → Fin k) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (K : Ω → Labels k) : Prop where
  measurable : ∀ f d c, MeasurableSet {ω | K ω f d = c}
  same : ∀ f : ℕ, 0 < f → ∀ S : Finset ℕ, (∀ d ∈ S, 0 < d) →
    ∀ t : ℕ → Fin k,
      μ.real {ω | ∀ d ∈ S, K ω f d = t d} = μ.real {ω | ∀ d ∈ S, K ω 1 d = t d}
  paths : ∀ᵐ ω ∂μ, Valid χ (K ω)

def InfinitePos (B : Set ℕ) := B.Infinite ∧ ∀ x ∈ B, 0 < x

def MonoPair (χ : ℕ → Fin k) (B : Set ℕ) (m : ℕ) (c : Fin k) :=
  ∀ x ∈ B, ∀ y ∈ B, χ (x + m*y) = c

def Good (χ : ℕ → Fin k) (m : ℕ) :=
  ∃ (B : Set ℕ) (c : Fin k), InfinitePos B ∧ MonoPair χ B m c

theorem scale_infinite {a : ℕ} (ha : 0 < a) {h : ℕ → ℕ}
    (hm : StrictMono h) (hp : ∀ i, 0 < h i) :
    InfinitePos (Set.range (fun i => a * h i)) := by
  have ht : StrictMono (fun i => a * h i) := fun _ _ lt => Nat.mul_lt_mul_of_pos_left (hm lt) ha
  refine ⟨Set.infinite_range_of_injective ht.injective, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact Nat.mul_pos ha (hp i)

end Weighted
end

/-! ## Scale -/

open MeasureTheory Topology Filter
open scoped ENNReal

namespace Weighted.Scale

variable {A : Type*} [MeasurableSpace A]

private noncomputable def avg (μ : ℕ → ProbabilityMeasure A) (n : ℕ) : ProbabilityMeasure A :=
  ⟨(↑(n + 1) : ℝ≥0∞)⁻¹ • (∑ i ∈ Finset.range (n+1), (μ i : Measure A)), by
    constructor
    rw [smul_apply, smul_eq_mul, sum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)⟩

private theorem avg_real (μ : ℕ → ProbabilityMeasure A) (n : ℕ) (S : Set A) :
    (avg μ n : Measure A).real S =
      ((n : ℝ)+1)⁻¹ * ∑ i ∈ Finset.range (n+1), (μ i : Measure A).real S := by
  change ((↑(n+1) : ℝ≥0∞)⁻¹ • (∑ i ∈ Finset.range (n+1), (μ i : Measure A)) : Measure A).real S = _
  rw [measureReal_def, smul_apply, smul_eq_mul, sum_apply,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add,
      Nat.cast_one, ENNReal.toReal_sum (by intros; finiteness)]
  rfl

private theorem avg_shift (μ : ℕ → ProbabilityMeasure A) (S : Set A) :
    Tendsto (fun n => (avg (fun i => μ (i+1)) n : Measure A).real S -
                      (avg μ n : Measure A).real S) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  rw [avg_real, avg_real, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun i => (μ i : Measure A).real S), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ)+1)⁻¹), one_div]
  apply mul_le_of_le_one_right (by positivity)
  apply abs_sub_le_iff.mpr
  constructor
  · exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one
  · exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one

variable [TopologicalSpace A] [T2Space A] [CompactSpace A] [BorelSpace A]
    [SecondCountableTopology A]

private theorem tendsto_clopen {μ : ProbabilityMeasure A} {μs : ℕ → ProbabilityMeasure A}
    (ht : Tendsto μs atTop (𝓝 μ)) {S : Set A} (hS : IsClopen S) :
    Tendsto (fun i => (μs i : Measure A).real S) atTop (𝓝 ((μ : Measure A).real S)) := by
  have t := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto ht
    (E := S) (by rw [hS.frontier_eq]; simp)
  exact (NNReal.continuous_coe.tendsto _).comp t

/-- Average successively over the powers of each generator. The first property preserves
all cylinder identities valid at every positive common rescaling. The second makes the
result invariant under each multiplier up to N. -/
theorem symmetrize (μ : ℕ → ProbabilityMeasure A) (N : ℕ) :
    ∃ ν : ℕ → ProbabilityMeasure A,
      (∀ b c S T, IsClopen S → IsClopen T →
        (∀ d : ℕ, 0 < d → (μ (b*d) : Measure A).real S = (μ (c*d) : Measure A).real T) →
        (ν b : Measure A).real S = (ν c : Measure A).real T) ∧
      (∀ b f : ℕ, 0 < f → f ≤ N → ∀ S, IsClopen S →
        (ν (b*f) : Measure A).real S = (ν b : Measure A).real S) := by
  induction N with
  | zero =>
    refine ⟨μ, ?_, ?_⟩
    · intro b c S T _ _ h
      simpa using h 1 (by decide)
    · intro b f hf h
      omega
  | succ n ih =>
    obtain ⟨ρ, hρ, hfix⟩ := ih
    let σ (m b : ℕ) := avg (fun j => ρ (b * (n+1)^j)) m
    obtain ⟨ν, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq σ
    have ht (b : ℕ) {S : Set A} (hS : IsClopen S) :
        Tendsto (fun j => (σ (φ j) b : Measure A).real S) atTop
          (𝓝 ((ν b : Measure A).real S)) :=
      tendsto_clopen (tendsto_pi_nhds.mp hlim b) hS
    refine ⟨ν, ?_, ?_⟩
    · intro b c S T hS hT h
      apply tendsto_nhds_unique (ht b hS)
      apply (ht c hT).congr'
      filter_upwards with j
      dsimp only [σ]
      rw [avg_real, avg_real]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply hρ _ _ _ _ hT hS
      intro d hd
      rw [mul_assoc, mul_assoc]
      exact (h _ (by positivity)).symm
    · intro b f hf hfn S hS
      rcases lt_or_eq_of_le hfn with hlt | rfl
      · apply tendsto_nhds_unique (ht _ hS)
        apply (ht b hS).congr'
        filter_upwards with j
        dsimp only [σ]
        rw [avg_real, avg_real]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_right_comm b f]
        exact (hfix _ f hf (by omega) _ hS).symm
      · apply sub_eq_zero.mp
        apply tendsto_nhds_unique ((ht _ hS).sub (ht b hS))
        have hm := (avg_shift (fun i => ρ (b * (n+1)^i)) S).comp hφ.tendsto_atTop
        have he : (fun i : ℕ => ρ (b * (n+1)^(i+1))) =
            (fun i : ℕ => ρ (b * (n+1) * (n+1)^i)) := by
          funext i
          rw [pow_succ', mul_assoc]
        rw [he] at hm
        exact hm

/-- Eliminate the common scale and take the limit over all finite squares.
Use for T the inverse images of finite cylinders in a single row.
For G use simultaneous realizability of the graphs in the given square. -/
theorem remove_scale_bounded {ι : Type*} (bound : ι → ℕ)
    (G : ℕ → Set A) (hG : ∀ n, IsClopen (G n)) (hmono : Antitone G)
    (T : ℕ → ι → Set A) (hT : ∀ f i, IsClopen (T f i))
    (h : ∀ N : ℕ, ∃ (β : ℕ → ι → ℝ) (μ : ℕ → ProbabilityMeasure A),
      ∀ b : ℕ, 0 < b → (μ b : Measure A).real (G N) = 1 ∧
        ∀ f, 0 < f → f ≤ N → ∀ i, bound i ≤ N → (μ b : Measure A).real (T f i) = β (b*f) i) :
    ∃ μ : ProbabilityMeasure A, (∀ᵐ a ∂(μ : Measure A), ∀ n, a ∈ G n) ∧
      ∀ f, 0 < f → ∀ i, (μ : Measure A).real (T f i) = (μ : Measure A).real (T 1 i) := by
  have stage (N : ℕ) : ∃ μ : ProbabilityMeasure A, (μ : Measure A).real (G N) = 1 ∧
      ∀ f, 0 < f → f ≤ N → ∀ i, bound i ≤ N → (μ : Measure A).real (T f i) = (μ : Measure A).real (T 1 i) := by
    obtain ⟨β, μ, hμ⟩ := h N
    obtain ⟨ν, hν, hi⟩ := symmetrize μ N
    refine ⟨ν 1, ?_, ?_⟩
    · have hfull := hν 1 1 (G N) Set.univ (hG N) isClopen_univ (by
        intro d hd
        simpa using (hμ d hd).1)
      simpa using hfull
    · intro f hf hfn i hiN
      refine Eq.trans ?_ (hi 1 f hf hfn _ (hT 1 i))
      refine hν 1 (1*f) _ _ (hT _ _) (hT _ _) ?_
      intro d hd
      rw [(hμ _ (by positivity)).2 f hf hfn i hiN, (hμ _ (by positivity)).2 1 (by decide) (by omega) i hiN]
      simp [mul_comm]
  choose μ hfull hrow using stage
  obtain ⟨ν, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq μ
  refine ⟨ν, ae_all_iff.mpr ?_, ?_⟩
  · intro n
    have hn : (ν : Measure A).real (G n) = 1 := by
      apply tendsto_nhds_unique (tendsto_clopen hlim (hG n))
      apply tendsto_const_nhds.congr'
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with j hj
      apply le_antisymm _ measureReal_le_one
      exact (hfull (φ j)).symm.le.trans (measureReal_mono (hmono hj))
    rw [ae_iff]
    change (ν : Measure A) (G n)ᶜ = 0
    apply (measureReal_eq_zero_iff).mp
    rw [measureReal_compl (hG n).isOpen.measurableSet, hn]
    simp
  · intro f hf i
    apply tendsto_nhds_unique (tendsto_clopen hlim (hT f i))
    apply (tendsto_clopen hlim (hT 1 i)).congr'
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (max f (bound i)))] with j hj
    exact (hrow _ f hf (le_max_left _ _ |>.trans hj) i (le_max_right _ _ |>.trans hj)).symm

/-- Version with full off-square row laws, e.g. after padding all rows identically. -/
theorem remove_scale {ι : Type*}
    (G : ℕ → Set A) (hG : ∀ n, IsClopen (G n)) (hmono : Antitone G)
    (T : ℕ → ι → Set A) (hT : ∀ f i, IsClopen (T f i))
    (h : ∀ N : ℕ, ∃ (β : ℕ → ι → ℝ) (μ : ℕ → ProbabilityMeasure A),
      ∀ b : ℕ, 0 < b → (μ b : Measure A).real (G N) = 1 ∧
        ∀ f, 0 < f → f ≤ N → ∀ i, (μ b : Measure A).real (T f i) = β (b*f) i) :
    ∃ μ : ProbabilityMeasure A, (∀ᵐ a ∂(μ : Measure A), ∀ n, a ∈ G n) ∧
      ∀ f, 0 < f → ∀ i, (μ : Measure A).real (T f i) = (μ : Measure A).real (T 1 i) := by
  refine remove_scale_bounded (fun _ => 0) G hG hmono T hT ?_
  intro N
  obtain ⟨β, μ, hμ⟩ := h N
  exact ⟨β, μ, fun b hb => ⟨(hμ b hb).1, fun f hf hfn i _ => (hμ b hb).2 f hf hfn i⟩⟩

end Weighted.Scale

/-! ## Square -/

namespace Weighted

open MeasureTheory

variable {k : ℕ}

/-- The path event for the N-square. An infinite witness is permitted. -/
def square (χ : ℕ → Fin k) (N : ℕ) : Set (Labels k) :=
  {K | ∀ D E, D ⊆ Finset.Icc 1 N → Admissible D E → Realizes χ K D E}

theorem square_clopen (χ : ℕ → Fin k) (N : ℕ) : IsClopen (square χ N) := by
  let I : Finset ℕ := Finset.Icc 1 N
  let r : Labels k → (I → I → Fin k) := fun K i j => K i j
  have hr : Continuous r := by
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (j : ℕ)).comp (continuous_apply (i : ℕ))
  have sat : square χ N = r ⁻¹' (r '' square χ N) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro K ⟨K', hK', hrK⟩ D E hD hE
    obtain ⟨h, hm, hp, hread⟩ := hK' D E hD hE
    refine ⟨h, hm, hp, ?_⟩
    intro d f x i path
    have hd : d ∈ D ∧ f ∈ D := by
      induction path with
      | start hd => exact ⟨hd, hd⟩
      | step _ edge _ ih => exact ⟨ih.1, (hE.inside edge).2.1⟩
    exact (hread path).trans
      (congrFun (congrFun hrK ⟨f, hD hd.2⟩) ⟨d, hD hd.1⟩)
  rw [sat]
  exact (isClopen_discrete _).preimage hr

end Weighted

/-! ## Line Law -/

namespace Weighted.Words
open MeasureTheory
def LineLaw {k : ℕ} (χ : ℕ → Fin k) :=
  ∀ N : ℕ, 0 < N →
    ∃ μ : ProbabilityMeasure (Labels k),
      (μ : Measure (Labels k)).real (square χ N) = 1 ∧
      ∀ f ∈ Finset.Icc 1 N, ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 f →
        ∀ t : ℕ → Fin k,
          (μ : Measure (Labels k)).real {w | ∀ d ∈ S, w f d = t d} =
          (μ : Measure (Labels k)).real {w | ∀ d ∈ S, w N d = t d}
end Weighted.Words

/-! ## Complete -/

namespace Weighted.Words

open MeasureTheory
open scoped ENNReal

/-- Couple two finite-valued observables of one probability space, with
both sample marginals unchanged. A zero-mass fibre contributes zero. -/
private theorem glue {X I : Type} [MeasurableSpace X] [Countable I]
    (μ : Measure X) [IsProbabilityMeasure μ] (p q : X → I)
    (hp : ∀ i, MeasurableSet {x | p x = i}) (hq : ∀ i, MeasurableSet {x | q x = i})
    (he : ∀ i, μ.real {x | p x = i} = μ.real {x | q x = i}) :
    ∃ γ : ProbabilityMeasure (X × X),
      MeasurePreserving Prod.fst (γ : Measure (X × X)) μ ∧
      MeasurePreserving Prod.snd (γ : Measure (X × X)) μ ∧
      ∀ᵐ z ∂(γ : Measure (X × X)), p z.1 = q z.2 := by
  let A (i : I) := {x | p x = i}
  let B (i : I) := {x | q x = i}
  have hAB (i : I) : μ (A i) = μ (B i) :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (he i)
  let γ := Measure.sum fun i => (μ (A i))⁻¹ • (μ.restrict (A i)).prod (μ.restrict (B i))
  have partition (r : X → I) (hr : ∀ i, MeasurableSet {x | r x = i})
      (S : Set X) (hS : MeasurableSet S) :
      μ S = ∑' i, μ (S ∩ {x | r x = i}) := by
    have hu : (⋃ i, S ∩ {x | r x = i}) = S := by ext x; simp
    have hd : Pairwise (Function.onFun Disjoint (fun i => S ∩ {x | r x = i})) := by
      intro i j hij
      exact Set.disjoint_left.mpr (fun _ h h' => hij (h.2.symm.trans h'.2))
    exact (congrArg μ hu.symm).trans (measure_iUnion hd (fun i => hS.inter (hr i)))
  have cancel (S U : Set X) : (μ U)⁻¹ * (μ U * μ (S ∩ U)) = μ (S ∩ U) := by
    by_cases h : μ U = 0
    · rw [measure_mono_null Set.inter_subset_right h, mul_zero, mul_zero]
    · exact ENNReal.inv_mul_cancel_left h (measure_ne_top _ _)
  have hfst : MeasurePreserving Prod.fst γ μ := by
    refine ⟨measurable_fst, ?_⟩
    ext S hS
    rw [Measure.map_apply measurable_fst hS, ← Set.prod_univ, partition p hp S hS,
      Measure.sum_apply_of_countable]
    apply tsum_congr
    intro i
    change ((μ (A i))⁻¹ • (μ.restrict (A i)).prod (μ.restrict (B i))) (S ×ˢ Set.univ) =
      μ (S ∩ A i)
    rw [smul_apply, smul_eq_mul, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply hS, ← hAB i, mul_comm (μ (S ∩ A i)), cancel]
  have hsnd : MeasurePreserving Prod.snd γ μ := by
    refine ⟨measurable_snd, ?_⟩
    ext S hS
    rw [Measure.map_apply measurable_snd hS, ← Set.univ_prod, partition q hq S hS,
      Measure.sum_apply_of_countable]
    apply tsum_congr
    intro i
    change ((μ (A i))⁻¹ • (μ.restrict (A i)).prod (μ.restrict (B i))) (Set.univ ×ˢ S) =
      μ (S ∩ B i)
    rw [smul_apply, smul_eq_mul, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply hS, hAB i, cancel]
  have hγ : IsProbabilityMeasure γ := by
    constructor
    simpa using hfst.measure_preimage MeasurableSet.univ.nullMeasurableSet
  refine ⟨⟨γ, hγ⟩, hfst, hsnd, Measure.ae_sum_iff.mpr ?_⟩
  intro i
  apply Measure.ae_smul_measure
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem ((hp i).prod (hq i))] with z hz
  exact hz.1.trans hz.2.symm

variable {k : ℕ}

private def cyl (f : ℕ) (S : Finset ℕ) (t : ℕ → Fin k) : Set (Labels k) :=
  {K | ∀ d ∈ S, K f d = t d}

private theorem cyl_clopen (f : ℕ) (S : Finset ℕ) (t : ℕ → Fin k) :
    IsClopen (cyl f S t) := by
  unfold cyl
  simp only [Set.ofPred_forall]
  refine isClopen_biInter_finset fun d _ => ?_
  have ht : Continuous (fun K : Labels k => K f d) :=
    (continuous_apply d).comp (continuous_apply f)
  exact (isClopen_discrete {t d}).preimage ht

/-- The path conditions only use entries in the lower triangle. -/
private theorem keep_square {χ : ℕ → Fin k} {N : ℕ} {K L : Labels k}
    (hK : K ∈ square χ N) (h : ∀ f d, 0 < d → d ≤ f → K f d = L f d) :
    L ∈ square χ N := by
  intro D E hD hE
  obtain ⟨a, ha, ha', hr⟩ := hK D E hD hE
  refine ⟨a, ha, ha', ?_⟩
  intro d f x i path
  have hdf : 0 < d ∧ d ≤ f := by
    induction path with
    | start hd => exact ⟨hE.pos _ hd, le_rfl⟩
    | step _ e _ ih => exact ⟨ih.1, ih.2.trans (hE.inside e).2.2.le⟩
  exact (hr path).trans (h _ _ hdf.1 hdf.2)

/-- Replace row f by the last row of a second sample, coupled over its
first f entries. All other row marginals are unchanged. -/
private theorem pad_row (χ : ℕ → Fin k) (N f : ℕ)
    (μ : Measure (Labels k)) [IsProbabilityMeasure μ]
    (hsq : μ.real (square χ N) = 1)
    (he : ∀ t, μ.real (cyl f (Finset.Icc 1 f) t) = μ.real (cyl N (Finset.Icc 1 f) t)) :
    ∃ ν : ProbabilityMeasure (Labels k),
      (ν : Measure (Labels k)).real (square χ N) = 1 ∧
      ∀ g S t, (ν : Measure (Labels k)).real (cyl g S t) =
        μ.real (cyl (if g = f then N else g) S t) := by
  let J := Finset.Icc 1 f
  let I := (J → Fin k)
  let r (g : ℕ) (K : Labels k) : I := fun d => K g d
  let extend (i : I) (d : ℕ) := if hd : d ∈ J then i ⟨d,hd⟩ else χ 0
  have hset (g : ℕ) (i : I) : {K | r g K = i} = cyl g J (extend i) := by
    ext K
    change r g K = i ↔ ∀ d ∈ J, K g d = extend i d
    constructor
    · rintro rfl d hd
      simp only [extend, hd, dite_true, r]
    · intro h
      funext d
      simpa only [extend, d.property, dite_true, r] using h d d.property
  have hm (g : ℕ) (i : I) : MeasurableSet {K | r g K = i} := by
    rw [hset]
    exact (cyl_clopen _ _ _).isOpen.measurableSet
  obtain ⟨γ, hfst, hsnd, hpin⟩ := glue μ (r f) (r N) (hm f) (hm N)
    (fun i => by rw [hset, hset]; exact he _)
  let L (z : Labels k × Labels k) (g : ℕ) := if g = f then z.2 N else z.1 g
  have hL : Measurable L := by
    apply measurable_pi_iff.mpr
    intro g
    by_cases hg : g = f
    · simp only [L, hg, ite_true]
      exact (measurable_pi_apply N).comp measurable_snd
    · simp only [L, hg, ite_false]
      exact (measurable_pi_apply g).comp measurable_fst
  refine ⟨γ.map L, ?_, ?_⟩
  · have hs : ∀ᵐ K ∂μ, K ∈ square χ N := by
      rw [ae_iff]
      change μ (square χ N)ᶜ = 0
      rw [measure_compl (square_clopen χ N).isOpen.measurableSet (measure_ne_top _ _),
        measure_univ, (ENNReal.toReal_eq_one_iff _).mp hsq, tsub_self]
    have hfull : L ⁻¹' square χ N =ᵐ[(γ : Measure (Labels k × Labels k))] Set.univ := by
      filter_upwards [hfst.quasiMeasurePreserving.ae hs, hpin] with z hz h
      refine ⟨fun _ => trivial, fun _ => keep_square hz ?_⟩
      intro g d hd hdg
      by_cases hg : g = f
      · subst g
        simpa only [L, ite_true, r] using congrFun h ⟨d, Finset.mem_Icc.mpr ⟨hd,hdg⟩⟩
      · simp only [L, hg, ite_false]
    rw [ProbabilityMeasure.toMeasure_map, measureReal_def,
      Measure.map_apply hL (square_clopen χ N).isOpen.measurableSet,
      measure_congr hfull, measure_univ, ENNReal.toReal_one]
  · intro g S t
    have hc := (cyl_clopen g S t).isOpen.measurableSet
    rw [ProbabilityMeasure.toMeasure_map, measureReal_def, Measure.map_apply hL hc]
    by_cases hg : g = f
    · have hp : L ⁻¹' cyl g S t = Prod.snd ⁻¹' cyl N S t := by
        ext z
        simp [cyl, L, hg]
      rw [hp, ite_eq_left hg]
      exact hsnd.measureReal_preimage (cyl_clopen N S t).isOpen.measurableSet.nullMeasurableSet
    · have hp : L ⁻¹' cyl g S t = Prod.fst ⁻¹' cyl g S t := by
        ext z
        simp [cyl, L, hg]
      rw [hp, ite_eq_right hg]
      exact hfst.measureReal_preimage hc.nullMeasurableSet

private theorem pad_all (χ : ℕ → Fin k) (h : LineLaw χ) (N : ℕ) (hN : 0 < N) :
    ∃ ν : ProbabilityMeasure (Labels k),
      (ν : Measure (Labels k)).real (square χ N) = 1 ∧
      ∀ f ∈ Finset.Icc 1 N, ∀ S t, (ν : Measure (Labels k)).real (cyl f S t) =
        (ν : Measure (Labels k)).real (cyl N S t) := by
  obtain ⟨μ, hs, he⟩ := h N hN
  have pad (D : Finset ℕ) (hD : D ⊆ Finset.Icc 1 N) :
      ∃ ν : ProbabilityMeasure (Labels k),
        (ν : Measure (Labels k)).real (square χ N) = 1 ∧
        ∀ g S t, (ν : Measure (Labels k)).real (cyl g S t) =
          (μ : Measure (Labels k)).real (cyl (if g ∈ D then N else g) S t) := by
    induction D using Finset.induction_on with
    | empty => exact ⟨μ, hs, fun _ _ _ => by simp⟩
    | @insert f D hf ih =>
      obtain ⟨ν, hv, hv'⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hD)
      have hrow (t : ℕ → Fin k) :
          (ν : Measure (Labels k)).real (cyl f (Finset.Icc 1 f) t) =
          (ν : Measure (Labels k)).real (cyl N (Finset.Icc 1 f) t) := by
        rw [hv', hv', ite_eq_right hf, ite_self]
        exact he f (hD (Finset.mem_insert_self _ _)) _ (Finset.Subset.refl _) t
      obtain ⟨ρ, hρ, hρ'⟩ := pad_row χ N f (ν : Measure (Labels k)) hv hrow
      refine ⟨ρ, hρ, ?_⟩
      intro g S t
      rw [hρ', hv']
      by_cases hg : g = f <;> simp [hg]
  obtain ⟨ν, hv, hv'⟩ := pad (Finset.Icc 1 N) (Finset.Subset.refl _)
  refine ⟨ν, hv, fun f hf S t => ?_⟩
  rw [hv', hv', ite_eq_left hf, ite_self]

/-- Complete each finite triangular law and take a weak limit. -/
theorem complete (χ : ℕ → Fin k) (h : LineLaw χ) :
    ∃ μ : ProbabilityMeasure (Labels k), CommonLaw χ (μ : Measure (Labels k)) id := by
  let T (f : ℕ) (i : Finset ℕ × (ℕ → Fin k)) := cyl f i.1 i.2
  have mono : Antitone (square χ) := by
    intro n m hnm K hK D E hD hE
    apply hK D E _ hE
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hD hx)
    exact Finset.mem_Icc.mpr ⟨h1, h2.trans hnm⟩
  have stage : ∀ N : ℕ, ∃ (β : ℕ → Finset ℕ × (ℕ → Fin k) → ℝ)
      (μ : ℕ → ProbabilityMeasure (Labels k)),
      ∀ b : ℕ, 0 < b → (μ b : Measure (Labels k)).real (square χ N) = 1 ∧
        ∀ f, 0 < f → f ≤ N → ∀ i, (μ b : Measure (Labels k)).real (T f i) = β (b*f) i := by
    intro N
    obtain ⟨ν, hv, hv'⟩ := pad_all χ h (N+1) (Nat.succ_pos N)
    refine ⟨fun _ i => (ν : Measure (Labels k)).real (T (N+1) i), fun _ => ν, ?_⟩
    intro b _
    constructor
    · apply le_antisymm measureReal_le_one
      exact hv.symm.le.trans (measureReal_mono (mono (Nat.le_succ N)))
    · intro f hf hfn i
      exact hv' f (Finset.mem_Icc.mpr ⟨hf, hfn.trans (Nat.le_succ N)⟩) i.1 i.2
  obtain ⟨μ, hpaths, hsame⟩ := Scale.remove_scale (square χ)
    (square_clopen χ) mono T (fun f i => cyl_clopen f i.1 i.2) stage
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro f d c
    have ht : Continuous (fun K : Labels k => K f d) :=
      (continuous_apply d).comp (continuous_apply f)
    exact ((isClopen_discrete {c}).preimage ht).isOpen.measurableSet
  · intro f hf S _ t
    exact hsame f hf (S, t)
  · filter_upwards [hpaths] with K hK
    intro D E hE
    apply hK (D.sup id) D E _ hE
    intro d hd
    exact Finset.mem_Icc.mpr ⟨hE.pos d hd, Finset.le_sup (f := id) hd⟩

end Weighted.Words

/-! ## Ellis -/

namespace Weighted.Ellis

variable {S : Type} [Semigroup S]

/-- An idempotent in a minimal left ideal. Every left translate of e
can in turn be translated back to e. -/
def MinId (e : S) : Prop :=
  e * e = e ∧ ∀ x : S, ∃ y : S, y * x * e = e

/-- A minimal closed left ideal exists by compactness. It contains an
idempotent by Ellis's theorem. The only continuity used is that of
multiplication by a fixed element on the right. -/
theorem exists_minId [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S]
    (rc : ∀ s : S, Continuous (fun t => t * s)) : ∃ e : S, MinId e := by
  let L : Set (Set S) := {K | K.Nonempty ∧ IsClosed K ∧ ∀ y ∈ K, ∀ x : S, x * y ∈ K}
  have htop : Set.univ ∈ L := ⟨Set.univ_nonempty,isClosed_univ,fun _ _ _ => trivial⟩
  have hchain : ∀ C ⊆ L, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ K ∈ L, ∀ J ∈ C, K ⊆ J := by
    intro C hc hlin hn
    have : Nonempty C := hn.to_subtype
    have hd : DirectedOn (· ⊇ ·) C := by
      intro A hA B hB
      rcases hlin.total hA hB with h | h
      · exact ⟨A,hA,Set.Subset.rfl,h⟩
      · exact ⟨B,hB,h,Set.Subset.rfl⟩
    have hcl : ∀ J ∈ C, IsClosed J := fun _ h => (hc h).2.1
    have hne : (⋂₀ C).Nonempty :=
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hd
        (fun _ h => (hc h).1) (fun J h => (hcl J h).isCompact) hcl
    refine ⟨⋂₀ C, ⟨hne, isClosed_sInter hcl, ?_⟩, fun _ h => Set.sInter_subset_of_mem h⟩
    intro y hy x
    exact Set.mem_sInter.mpr fun J h => (hc h).2.2 y (Set.mem_sInter.mp hy J h) x
  obtain ⟨K,_,hm⟩ := zorn_superset_nonempty L hchain Set.univ htop
  obtain ⟨hK,hc,hl⟩ := hm.1
  obtain ⟨e,he,hid⟩ := exists_idempotent_in_compact_subsemigroup rc K hK hc.isCompact
    (fun x _ y hy => hl y hy x)
  refine ⟨e,hid,fun x => ?_⟩
  let I := Set.range (fun y : S => y * (x * e))
  have hI : I ∈ L := by
    refine ⟨Set.range_nonempty _, (isCompact_range (rc (x*e))).isClosed, ?_⟩
    rintro _ ⟨y,rfl⟩ z
    exact ⟨z*y,mul_assoc z y _⟩
  have hsub : I ⊆ K := Set.range_subset_iff.mpr fun y => hl _ (hl e he x) y
  obtain ⟨y,hy⟩ := hm.le_of_le hI hsub he
  exact ⟨y, (mul_assoc y x e).trans hy⟩

variable {e : S}

/-- In the corner eSe, every element has a two-sided inverse. -/
theorem MinId.inv (he : MinId e) (x : S) (hx : e*x = x) (hy : x*e = x) :
    ∃ y : S, e*y = y ∧ y*e = y ∧ x*y = e ∧ y*x = e := by
  obtain ⟨r,hr⟩ := he.2 x
  rw [mul_assoc,hy] at hr
  let y := e*r*e
  have hl : e*y = y := by unfold y; rw [← mul_assoc,← mul_assoc,he.1]
  have hu : y*e = y := by unfold y; rw [mul_assoc,he.1]
  have hleft : y*x = e := by unfold y; rw [mul_assoc,hx,mul_assoc,hr,he.1]
  obtain ⟨s,hs⟩ := he.2 y
  rw [mul_assoc,hu] at hs
  refine ⟨y,hl,hu,?_,hleft⟩
  calc
    x*y = (s*y)*x*y := by rw [hs,hx]
    _ = e := by rw [mul_assoc s y x,hleft,mul_assoc,hl,hs]

/-- A surjective homomorphism preserves minimal idempotents. -/
theorem MinId.surj {T : Type} [Semigroup T] (he : MinId e)
    (f : S →ₙ* T) (hf : Function.Surjective f) : MinId (f e) := by
  refine ⟨(map_mul f e e).symm.trans (congrArg f he.1), ?_⟩
  intro x
  obtain ⟨u,rfl⟩ := hf x
  obtain ⟨v,hv⟩ := he.2 u
  exact ⟨f v, by rw [← map_mul,← map_mul,hv]⟩

end Weighted.Ellis

/-! ## Divisible ultrafilters -/

namespace Weighted.Ellis
open Filter
attribute [local instance] Ultrafilter.add
noncomputable section

/-- The intersection of the closures of all positive-integer multiple subgroups. -/
def DivisibleUF (A : Type) [AddCommGroup A] :=
  {p : Ultrafilter A // ∀ n : ℕ, 0 < n → ∀ᶠ x in (p : Filter A), ∃ y : A, n • y = x}

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def raw (p : DivisibleUF A) : Ultrafilter A := p.val

theorem raw_dvd (p : DivisibleUF A) (n : ℕ) (hn : 0 < n) :
    ∀ᶠ x in (raw p : Filter A), ∃ y : A, n • y = x := p.property n hn

theorem raw_injective : Function.Injective (raw (A := A)) := fun _ _ h => Subtype.ext h

instance : Nonempty (DivisibleUF A) := by
  refine ⟨⟨pure (0 : A), ?_⟩⟩
  intro n _
  rw [Ultrafilter.coe_pure, eventually_pure]
  exact ⟨0, smul_zero _⟩

private def divMul (p q : DivisibleUF A) : DivisibleUF A := by
  refine ⟨raw p + raw q, ?_⟩
  intro n hn
  rw [Ultrafilter.eventually_add]
  filter_upwards [raw_dvd p n hn] with x hx
  filter_upwards [raw_dvd q n hn] with y hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a+b, smul_add _ _ _⟩

instance : Semigroup (DivisibleUF A) where
  mul := divMul
  mul_assoc p q r := by
    apply raw_injective
    change (raw p + raw q) + raw r = raw p + (raw q + raw r)
    apply Ultrafilter.coe_injective
    apply Filter.ext'
    intro P
    simp only [Ultrafilter.eventually_add, add_assoc]

theorem raw_mul (p q : DivisibleUF A) : raw (p*q) = raw p + raw q := rfl

instance : TopologicalSpace (DivisibleUF A) := by
  unfold DivisibleUF
  infer_instance

instance : T2Space (DivisibleUF A) := by
  unfold DivisibleUF
  infer_instance

instance : CompactSpace (DivisibleUF A) := by
  unfold DivisibleUF
  apply (isCompact_iff_compactSpace (s := {p : Ultrafilter A |
    ∀ n : ℕ, 0 < n → ∀ᶠ x in (p : Filter A), ∃ y : A, n • y = x})).mp
  apply IsClosed.isCompact
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    ultrafilter_isClosed_basic {x : A | ∃ y : A, n • y = x}

theorem raw_cont : Continuous (raw (A := A)) := continuous_subtypeVal

theorem div_right_cont (s : DivisibleUF A) : Continuous (fun t => t * s) := by
  have hc : Continuous (fun t : DivisibleUF A => raw t + raw s) := by
    apply ultrafilterBasis_is_basis.continuous_iff.mpr
    rintro _ ⟨U, rfl⟩
    exact (ultrafilter_isOpen_basic {x : A | ∀ᶠ y in (raw s : Filter A), x + y ∈ U}).preimage
      raw_cont
  exact hc.subtype_mk fun t => (divMul t s).property

private def divMap (f : A →+ B) (p : DivisibleUF A) : DivisibleUF B := by
  refine ⟨(raw p).map f, ?_⟩
  intro n hn
  rw [Ultrafilter.coe_map, eventually_map]
  filter_upwards [raw_dvd p n hn] with x hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨f y, (map_nsmul f n y).symm⟩

def push (f : A →+ B) : DivisibleUF A →ₙ* DivisibleUF B where
  toFun := divMap f
  map_mul' p q := by
    apply raw_injective
    change Ultrafilter.map f (raw p + raw q) =
      Ultrafilter.map f (raw p) + Ultrafilter.map f (raw q)
    apply Ultrafilter.coe_injective
    apply Filter.ext'
    intro P
    simp only [Ultrafilter.eventually_add, Ultrafilter.coe_map, eventually_map, map_add]

theorem raw_push (f : A →+ B) (p : DivisibleUF A) : raw (push f p) = (raw p).map f := rfl

/-- Any additive homomorphism whose image contains nB, for a fixed positive
n, induces a surjection on divisible ultrafilters. We extend the filter
generated by the pullbacks of the target ultrafilter and all mA. This
avoids needing division maps or any torsion-free hypothesis. -/
theorem push_surj (f : A →+ B) (g : B →+ A) (n : ℕ) (hn : 0 < n)
    (h : ∀ x, f (g x) = n • x) : Function.Surjective (push f) := by
  intro p
  let F : Filter A := {
    sets := {s | ∃ m : ℕ, 0 < m ∧ ∃ U ∈ (raw p : Filter B),
      ∀ a : A, f (m • a) ∈ U → m • a ∈ s}
    univ_sets := ⟨1, Nat.one_pos, Set.univ, univ_mem, fun _ _ => trivial⟩
    sets_of_superset := by
      rintro _ _ ⟨m, hm, U, hU, hs⟩ hsub
      exact ⟨m, hm, U, hU, fun a ha => hsub (hs a ha)⟩
    inter_sets := by
      rintro _ _ ⟨m, hm, U, hU, hs⟩ ⟨k, hk, V, hV, ht⟩
      refine ⟨m*k, Nat.mul_pos hm hk, U ∩ V, inter_mem hU hV, ?_⟩
      intro a ha
      constructor
      · rw [mul_smul] at *
        exact hs (k • a) ha.1
      · rw [Nat.mul_comm m k, mul_smul] at *
        exact ht (m • a) ha.2 }
  have hF : F.NeBot := by
    rw [neBot_iff]
    intro he
    have hem : (∅ : Set A) ∈ F := by rw [he]; simp
    obtain ⟨m, hm, U, hU, hs⟩ := hem
    obtain ⟨z, hz, y, hy⟩ := ((eventually_mem_set.mpr hU).and
      (raw_dvd p (m*n) (Nat.mul_pos hm hn))).exists
    have eq : f (m • g y) = z := by rw [map_nsmul, h, ← mul_smul, hy]
    exact hs (g y) (eq.symm ▸ hz)
  obtain ⟨q, hq⟩ := Ultrafilter.exists_le F
  have hdiv (m : ℕ) (hm : 0 < m) : ∀ᶠ x in (q : Filter A), ∃ y : A, m • y = x := by
    exact hq ⟨m, hm, Set.univ, univ_mem, fun a _ => ⟨a, rfl⟩⟩
  refine ⟨⟨q, hdiv⟩, raw_injective ?_⟩
  change q.map f = raw p
  apply Ultrafilter.eq_of_le
  rw [Ultrafilter.coe_map]
  intro U hU
  exact hq ⟨1, Nat.one_pos, U, hU, fun _ ha => ha⟩

theorem push_cont (f : A →+ B) : Continuous (push f) := by
  have hc : Continuous (fun t : DivisibleUF A => (raw t).map f) := by
    apply ultrafilterBasis_is_basis.continuous_iff.mpr
    rintro _ ⟨U, rfl⟩
    exact (ultrafilter_isOpen_basic (f ⁻¹' U)).preimage raw_cont
  exact hc.subtype_mk fun t => (divMap f t).property

end
end Weighted.Ellis

/-! ## Forms -/

namespace Weighted.Ellis
open Filter
attribute [local instance] Ultrafilter.add
noncomputable section

abbrev DU := DivisibleUF ℤ
abbrev DU2 := DivisibleUF (ℤ × ℤ)

private def dotHom (v : ℤ × ℤ) : (ℤ × ℤ) →+ ℤ where
  toFun x := v.1*x.1 + v.2*x.2
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring

def form (v : ℤ × ℤ) : DU2 →ₙ* DU := push (dotHom v)

theorem form_raw (v : ℤ × ℤ) (p : DU2) :
    raw (form v p) = (raw p).map (fun x => v.1*x.1 + v.2*x.2) := rfl

theorem form_cont (v : ℤ × ℤ) : Continuous (form v) := push_cont _

def dil (d : ℕ) : DU →ₙ* DU := push (AddMonoidHom.mulLeft (d : ℤ))

theorem dil_raw (d : ℕ) (p : DU) :
    raw (dil d p) = (raw p).map (fun x => (d : ℤ)*x) := rfl

theorem dil_cont (d : ℕ) : Continuous (dil d) := push_cont _

theorem dil_surj (d : ℕ) (hd : 0 < d) : Function.Surjective (dil d) :=
  push_surj _ (AddMonoidHom.id ℤ) d hd (fun x => (nsmul_eq_mul d x).symm)

theorem dil_inj (d : ℕ) (hd : 0 < d) : Function.Injective (dil d) := by
  intro p q he
  have h := congrArg (fun z : DU => (raw z : Filter ℤ)) he
  change (raw (dil d p) : Filter ℤ) = (raw (dil d q) : Filter ℤ) at h
  rw [dil_raw, dil_raw, Ultrafilter.coe_map, Ultrafilter.coe_map] at h
  exact raw_injective (Ultrafilter.coe_injective (Filter.map_injective
    (fun _ _ hx => mul_left_cancel₀ (show (d : ℤ) ≠ 0 by positivity) hx) h))

private def ray (u : ℤ × ℤ) : ℤ →+ (ℤ × ℤ) where
  toFun x := (u.1*x, u.2*x)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [mul_add]

private lemma form_ray (v u : ℤ × ℤ) (p : DU) :
    raw (form v (push (ray u) p)) =
      (raw p).map (fun x => (v.1*u.1 + v.2*u.2)*x) := by
  rw [form_raw, raw_push, Ultrafilter.map_map]
  congr 1
  funext x
  change v.1*(u.1*x) + v.2*(u.2*x) = _
  ring

theorem form_surj (v : ℤ × ℤ) (hv : v ≠ 0) : Function.Surjective (form v) := by
  have hp : 0 < v.1*v.1 + v.2*v.2 := by
    by_cases h : v.1 = 0
    · have h' : v.2 ≠ 0 := fun hh => hv (Prod.ext h hh)
      simpa [h, sq] using sq_pos_of_ne_zero h'
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.2]
  intro E
  obtain ⟨p, rfl⟩ := dil_surj (v.1*v.1 + v.2*v.2).toNat (by omega) E
  refine ⟨push (ray v) p, raw_injective ?_⟩
  rw [form_ray, dil_raw, Int.toNat_of_nonneg hp.le]

/-- Any two nonparallel integer linear forms separate the two coordinates
even on divisible ultrafilters. Multiplying the kernel vector by the signed
determinant realizes its positive square in the other coordinate. -/
theorem form_sep (v w : ℤ × ℤ) (h : v.1*w.2 ≠ v.2*w.1) (E : DU) :
    ∃ a : DU2, form v a = E ∧
      ∀ x : DU, form w a * x = x ∧ x * form w a = x := by
  let t := v.1*w.2 - v.2*w.1
  let u : ℤ × ℤ := (w.2*t, -(w.1*t))
  have hp : 0 < t^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have hu : v.1*u.1 + v.2*u.2 = t^2 := by dsimp [u,t]; ring
  have hz : w.1*u.1 + w.2*u.2 = 0 := by dsimp [u]; ring
  obtain ⟨p, rfl⟩ := dil_surj (t^2).toNat (by omega) E
  refine ⟨push (ray u) p, raw_injective ?_, ?_⟩
  · rw [form_ray, hu, dil_raw, Int.toNat_of_nonneg hp.le]
  · have he : raw (form w (push (ray u) p)) = pure 0 := by
      rw [form_ray, hz]
      apply Ultrafilter.coe_injective
      apply Filter.ext'
      intro P
      rw [Ultrafilter.coe_map, eventually_map, Ultrafilter.coe_pure, eventually_pure]
      simp
    intro x
    constructor <;> apply raw_injective <;> rw [raw_mul, he] <;>
      apply Ultrafilter.coe_injective <;> apply Filter.ext' <;> intro P <;>
      simp [Ultrafilter.eventually_add, Ultrafilter.coe_pure]

end
end Weighted.Ellis

/-! ## Sandwich -/

namespace Weighted.Ellis
variable {T : Type} [Semigroup T]

/-- Right multiplication is injective when restricted to a single
minimal left ideal. -/
theorem MinId.cancel {v : T} (hv : MinId v) {p q : T} (b : T)
    (hp : p*v = p) (hq : q*v = q) (h : p*b = q*b) : p = q := by
  obtain ⟨r,_,_,hr,_⟩ := hv.inv (v*b*v)
    (by rw [← mul_assoc,← mul_assoc,hv.1]) (by rw [mul_assoc,hv.1])
  have reduce (x : T) (hx : x*v = x) : x*b*v*r = x := by
    calc
      x*b*v*r = x*(v*b*v*r) := by rw [← mul_assoc,← mul_assoc,← mul_assoc,hx]
      _ = x := by rw [hr,hx]
  exact (reduce p hp).symm.trans (by rw [h,reduce q hq])

private theorem corner_exists {z v : T} (hz : MinId z) (hv : MinId v) :
    ∃ c : T, MinId c ∧ z*c = c ∧ c*z = z ∧ v*c = v ∧ c*v = c := by
  obtain ⟨r,hr,hr',_,h⟩ := hz.inv (z*v*z)
    (by rw [← mul_assoc,← mul_assoc,hz.1]) (by rw [mul_assoc,hz.1])
  let c := r*v
  have h1 : z*c = c := by unfold c; rw [← mul_assoc,hr]
  have h2 : c*z = z := by rw [← mul_assoc,← mul_assoc,hr'] at h; exact h
  have h3 : c*v = c := by unfold c; rw [mul_assoc,hv.1]
  have h4 : v*c = v := hv.cancel z (by rw [mul_assoc,h3]) hv.1 (by rw [mul_assoc,h2])
  have hid : c*c = c := by
    calc
      c*c = c*(z*c) := by rw [h1]
      _ = c := by rw [← mul_assoc,h2,h1]
  refine ⟨c,⟨hid,?_⟩,h1,h2,h4,h3⟩
  intro x
  obtain ⟨y,hy⟩ := hv.2 (x*c)
  rw [mul_assoc,mul_assoc,h3,← mul_assoc] at hy
  exact ⟨c*y, by rw [mul_assoc,mul_assoc,← mul_assoc y x c,hy,h3]⟩

/-- The idempotent in the right ideal of z and the left ideal of v. -/
noncomputable def corner {z v : T} (hz : MinId z) (hv : MinId v) : T :=
  (corner_exists hz hv).choose

theorem corner_spec {z v : T} (hz : MinId z) (hv : MinId v) :
    MinId (corner hz hv) ∧ z * corner hz hv = corner hz hv ∧
    corner hz hv * z = z ∧ v * corner hz hv = v ∧ corner hz hv * v = corner hz hv :=
  (corner_exists hz hv).choose_spec

private theorem restore {v : T} (hv : MinId v) {p b i E : T} (hp : p*v = p)
    (hE : E*v = E) (hib : i*b = i) (hi : i*(b*E*b) = b) : p*i*E = p := by
  apply hv.cancel b _ hp
  · calc
      p*i*E*b = p*(i*(b*E*b)) := by simp only [← mul_assoc, hib]
      _ = p*b := by rw [hi]
  · rw [mul_assoc,hE]

private theorem reduced {b e f z i j : T} (he : MinId e) (hf : MinId f) (hz : MinId z)
    (hib : i*b = i) (hi : i*(b * corner hz hf * b) = b)
    (hbj : b*j = j) (hjb : j*b = j) (hj : j*(b * e * b) = b) :
    f * (i * (b * corner hz he * b) * j) * e = f * corner hz he := by
  obtain ⟨_,hze,_,_,hee⟩ := corner_spec hz he
  obtain ⟨_,_,hfz,_,hff⟩ := corner_spec hz hf
  have hz' : corner hz hf * corner hz he = corner hz he := by
    calc
      _ = corner hz hf * (z * corner hz he) := by rw [hze]
      _ = _ := by rw [← mul_assoc,hfz,hze]
  have hf' : f*i*corner hz hf = f := restore hf hf.1 hff hib hi
  have he' : corner hz he*j*e = corner hz he := restore he hee he.1 hjb hj
  have hs : f*i*corner hz he = f*corner hz he := by
    calc
      _ = f*i*(corner hz hf * corner hz he) := by rw [hz']
      _ = _ := by rw [← mul_assoc,hf']
  calc
    _ = f*i*corner hz he*(b*j)*e := by
      rw [← mul_assoc i,← mul_assoc i,hib]
      simp only [mul_assoc]
    _ = f*corner hz he := by
      rw [hs,hbj,mul_assoc f,mul_assoc f,he']

variable {S : Type} [Semigroup S]

/-- Adjust the middle factor in the group hSh while preserving P. -/
theorem adjust (h : S) (hh : MinId h) (π : S →ₙ* T) (hp : Function.Surjective π)
    (P : S → Prop) (ph : P h) (pm : ∀ x y, P x → P y → P (x*y))
    (pinv : ∀ x y, h*y=y → y*h=y → x*y=h → y*x=h → P x → P y)
    (iso : ∀ E : T, E*E=E → ∃ g : S, h*g=g ∧ g*h=g ∧ π g = π h * E * π h ∧ P g)
    {e f z : T} (he : MinId e) (hf : MinId f) (hz : MinId z) :
    ∃ g : S, h*g=g ∧ g*h=g ∧ P g ∧ f * π g * e = f * corner hz he := by
  -- The image of the identity of the corner is again a minimal idempotent.
  have _ := hh.surj π hp
  obtain ⟨u,hu,hu',hπu,pu⟩ := iso (corner hz hf) (corner_spec hz hf).1.1
  obtain ⟨w,_,_,hπw,pw⟩ := iso (corner hz he) (corner_spec hz he).1.1
  obtain ⟨v,hv,hv',hπv,pv⟩ := iso e he.1
  obtain ⟨i,hi,hi',hui,hiu⟩ := hh.inv u hu hu'
  obtain ⟨j,hj,hj',hvj,hjv⟩ := hh.inv v hv hv'
  have pi' := pinv u i hi hi' hui hiu pu
  have pj' := pinv v j hj hj' hvj hjv pv
  refine ⟨h*(i*w*j), by rw [← mul_assoc,hh.1], by rw [mul_assoc,mul_assoc,hj'],
    pm _ _ ph (pm _ _ (pm _ _ pi' pw) pj'),?_⟩
  have hπi : π i * π h = π i := by rw [← map_mul,hi']
  have hπj : π j * π h = π j := by rw [← map_mul,hj']
  have hli : π i * (π h * corner hz hf * π h) = π h := by rw [← hπu,← map_mul,hiu]
  have hlj : π j * (π h * e * π h) = π h := by rw [← hπv,← map_mul,hjv]
  have hbj : π h * π j = π j := by rw [← map_mul,hj]
  have hii : π h * π i = π i := by rw [← map_mul,hi]
  rw [map_mul,map_mul,map_mul,hπw,← mul_assoc (π h),← mul_assoc (π h),hii]
  exact reduced he hf hz hπi hli hbj hπj hlj

end Weighted.Ellis

/-! ## Isolate -/

namespace Weighted.Ellis

variable {S T I : Type} [Semigroup S] [Semigroup T] [Fintype I]

/-- Isolate one coordinate by taking successive differences in hSh.
A constant preimage of E is used to initialize the differences, even if
there are no other coordinates. No rearrangement of factors is used. -/
theorem isolate (h : S) (hh : MinId h) (π : I → S →ₙ* T) (i : I) (E : T)
    (he : E * E = E)
    (sep : ∀ j, j ≠ i → ∃ a : S, π i a = E ∧ ∀ x : T, π j a * x = x ∧ x * π j a = x)
    (liftE : ∃ a : S, π i a = E) :
    ∃ g : S, h*g = g ∧ g*h = g ∧ π i g = π i h * E * π i h ∧
      ∀ j, j ≠ i → π j g = π j h := by
  classical
  let _ : Nonempty S := ⟨h⟩
  let good (x : S) := h*x = x ∧ x*h = x
  have ex (x : S) (hx : good x) : ∃ y : S, good y ∧ x*y=h ∧ y*x=h := by
    obtain ⟨y,h₁,h₂,h₃,h₄⟩ := hh.inv x hx.1 hx.2
    exact ⟨y,⟨h₁,h₂⟩,h₃,h₄⟩
  choose! inv hinv using ex
  have hom (j : I) {x y : S} (hx : good x) (hy : good y) (hxy : π j x = π j y) :
      π j (inv x) = π j (inv y) := by
    calc
      π j (inv x) = π j (inv x) * π j h := by rw [← map_mul, (hinv x hx).1.2]
      _ = π j (inv x) * (π j y * π j (inv y)) := by rw [← map_mul (π j) y (inv y), (hinv y hy).2.1]
      _ = π j (inv y) := by
        rw [← mul_assoc, ← hxy, ← map_mul, (hinv x hx).2.2,
          ← map_mul, (hinv y hy).1.1]
  have hg (x : S) : good (h*x*h) :=
    ⟨by rw [← mul_assoc, ← mul_assoc, hh.1], by rw [mul_assoc, hh.1]⟩
  have gmul {x y : S} (hx : good x) (hy : good y) : good (x*inv y) :=
    ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, (hinv y hy).1.2]⟩
  have gh : good h := ⟨hh.1,hh.1⟩
  have kill (j : I) {x y : S} (hx : good x) (hy : good y) (hxy : π j x = π j y) :
      π j (x*inv y) = π j h := by
    rw [map_mul, hxy, ← map_mul, (hinv y hy).2.1]
  have keep (j : I) {x y : S} (hx : good x) (hy : good y) (hxy : π j y = π j h) :
      π j (x*inv y) = π j x := by
    have hv : inv h = h := ((hinv h gh).1.1).symm.trans (hinv h gh).2.1
    rw [map_mul, hom j hy gh hxy, hv, ← map_mul, hx.2]
  let target := π i h * E * π i h
  have build (s : Finset I) (hi : i ∉ s) :
      ∃ F : S → S, (∀ x, good (F x)) ∧
      (∀ x, π i x = π i h → π i (F x) = target) ∧
      (∀ x, π i x = π i h * E → π i (F x) = π i h) ∧
      (∀ j ∈ s, ∀ x, π j (F x) = π j h) ∧
      (∀ j x y, π j x = π j y → π j (F x) = π j (F y)) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a,ha⟩ := liftE
      have ha' : π i (h*a*h) = target := by rw [map_mul,map_mul,ha]
      have hid : π i h * π i h = π i h := by rw [← map_mul,hh.1]
      refine ⟨fun x => (h*a*h)*inv (h*x*h), fun x => gmul (hg a) (hg x), ?_, ?_, ?_, ?_⟩
      · intro x hx
        exact (keep i (hg a) (hg x) (by rw [map_mul,map_mul,hx,hid,hid])).trans ha'
      · intro x hx
        apply kill i (hg a) (hg x)
        rw [ha',map_mul,map_mul,hx,← mul_assoc (π i h) (π i h),hid]
      · simp
      · intro j x y hxy
        rw [map_mul, map_mul (π j) (h*a*h) (inv (h*y*h)),
          hom j (hg x) (hg y) (by simp only [map_mul,hxy])]
    | @insert j s _ ih =>
      simp only [Finset.mem_insert, not_or] at hi
      obtain ⟨hj,hs⟩ := hi
      obtain ⟨a,ha,had⟩ := sep j (Ne.symm hj)
      obtain ⟨F,hF,hkeep,hkill,hold,hmap⟩ := ih hs
      refine ⟨fun x => F x * inv (F (x*a)),fun x => gmul (hF x) (hF _),?_,?_,?_,?_⟩
      · intro x hx
        exact (keep i (hF x) (hF (x*a)) (hkill _ (by rw [map_mul,hx,ha]))).trans
          (hkeep x hx)
      · intro x hx
        apply kill i (hF x) (hF (x*a))
        rw [hkill x hx,hkill (x*a) (by rw [map_mul,hx,ha,mul_assoc,he])]
      · intro k hk x
        apply kill k (hF x) (hF (x*a))
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hmap _ _ _ (by rw [map_mul,(had _).2])
        · rw [hold k hk,hold k hk]
      · intro k x y hxy
        have hh' := hom k (hF (x*a)) (hF (y*a))
          (hmap k _ _ (by rw [map_mul,hxy,map_mul]))
        rw [map_mul,map_mul (π k) (F y),hmap k x y hxy,hh']
  obtain ⟨F,hF,ht,_,hf,_⟩ := build (Finset.univ.erase i) (Finset.notMem_erase _ _)
  exact ⟨F h,(hF h).1,(hF h).2,ht h rfl,
    fun j hj => hf j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩) h⟩

/-- With at least two coordinates the separating family supplies the
initial preimage, so no additional surjectivity hypothesis is needed. -/
theorem isolate_nontrivial [Nontrivial I]
    (h : S) (hh : MinId h) (π : I → S →ₙ* T) (i : I) (E : T)
    (he : E * E = E)
    (sep : ∀ j, j ≠ i → ∃ a : S, π i a = E ∧ ∀ x : T, π j a * x = x ∧ x * π j a = x) :
    ∃ g : S, h*g = g ∧ g*h = g ∧ π i g = π i h * E * π i h ∧
      ∀ j, j ≠ i → π j g = π j h := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨a,ha,_⟩ := sep j hj
  exact isolate h hh π i E he sep ⟨a,ha⟩

end Weighted.Ellis

/-! ## Lift -/

namespace Weighted.Ellis
open Filter
attribute [local instance] Ultrafilter.add

/-- Every idempotent of a right translate of a minimal left ideal is minimal. -/
private theorem minimal_in_translate {S : Type} [Semigroup S] {m : S}
    (hm : MinId m) (y h : S) (hh : h ∈ Set.range (fun z => z * (m * y)))
    (hid : h * h = h) : MinId h := by
  refine ⟨hid, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := hh
  obtain ⟨w, hw⟩ := hm.2 (x*z)
  refine ⟨z*w, ?_⟩
  calc
    z*w*x*(z*(m*y)) = z * ((w*(x*z)*m)*y) := by simp only [mul_assoc]
    _ = _ := by rw [hw]

private theorem simultaneous_forms (v u : DU) :
    ∃ p : DU2, form (1,0) p = v ∧ form (0,1) p = u := by
  obtain ⟨a, ha, ha'⟩ := form_sep (1,0) (0,1) (by norm_num) v
  obtain ⟨b, hb, hb'⟩ := form_sep (0,1) (1,0) (by norm_num) u
  exact ⟨a*b, by rw [map_mul, ha, (hb' v).2], by rw [map_mul, hb, (ha' u).1]⟩

/-- Prescribe both minimal idempotent marginals simultaneously.
The target fibre meets a translated minimal left ideal, and its intersection
with that ideal is a compact subsemigroup. -/
theorem lift_pair {v u : DU} (hv : MinId v) (hu : MinId u) :
    ∃ h : DU2, MinId h ∧ form (1,0) h = v ∧ form (0,1) h = u := by
  obtain ⟨m, hm⟩ := exists_minId (S := DU2) div_right_cont
  obtain ⟨y, hy₁, hy₂⟩ := simultaneous_forms v u
  obtain ⟨r, hr⟩ := hv.2 (form (1,0) m)
  obtain ⟨s, hs⟩ := hu.2 (form (0,1) m)
  obtain ⟨z, hz₁, hz₂⟩ := simultaneous_forms r s
  let I := Set.range (fun x : DU2 => x * (m * y))
  let K := I ∩ {p | form (1,0) p = v} ∩ {p | form (0,1) p = u}
  have hne : K.Nonempty := by
    refine ⟨z*(m*y), ⟨⟨z, rfl⟩, ?_⟩, ?_⟩
    · change form (1,0) (z*(m*y)) = v
      rw [map_mul, map_mul, hz₁, hy₁, ← mul_assoc, hr]
    · change form (0,1) (z*(m*y)) = u
      rw [map_mul, map_mul, hz₂, hy₂, ← mul_assoc, hs]
  have hc : IsCompact K :=
    ((isCompact_range (div_right_cont (m*y))).inter_right
      (isClosed_eq (form_cont _) continuous_const)).inter_right
        (isClosed_eq (form_cont _) continuous_const)
  have hmul : ∀ a ∈ K, ∀ b ∈ K, a*b ∈ K := by
    rintro a ⟨⟨_, ha₁⟩, ha₂⟩ b ⟨⟨hb, hb₁⟩, hb₂⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨t, rfl⟩ := hb
      exact ⟨a*t, mul_assoc a t _⟩
    · change form (1,0) a = v at ha₁
      change form (1,0) b = v at hb₁
      change form (1,0) (a*b) = v
      rw [map_mul, ha₁, hb₁, hv.1]
    · change form (0,1) a = u at ha₂
      change form (0,1) b = u at hb₂
      change form (0,1) (a*b) = u
      rw [map_mul, ha₂, hb₂, hu.1]
  obtain ⟨h, hh, hid⟩ :=
    exists_idempotent_in_compact_subsemigroup div_right_cont K hne hc hmul
  exact ⟨h, minimal_in_translate hm y h hh.1.1 hid, hh.1.2, hh.2⟩

private theorem factorial_filter :
    ∃ p : DU, ∀ b : ℤ, ∀ᶠ x in (raw p : Filter ℤ), b < x := by
  let f : ℕ → ℤ := fun n => n.factorial
  obtain ⟨p, hp⟩ := Ultrafilter.exists_le (Filter.map f atTop)
  have hdiv (n : ℕ) (hn : 0 < n) : ∀ᶠ x in (p : Filter ℤ), ∃ y : ℤ, n • y = x := by
    apply Eventually.filter_mono hp
    rw [eventually_map]
    filter_upwards [eventually_ge_atTop n] with k hk
    obtain ⟨a, ha⟩ := Nat.dvd_factorial hn hk
    refine ⟨a, ?_⟩
    rw [nsmul_eq_mul]
    unfold f
    exact_mod_cast ha.symm
  refine ⟨⟨p,hdiv⟩, fun b => ?_⟩
  apply Eventually.filter_mono hp
  rw [eventually_map]
  filter_upwards [eventually_gt_atTop b.toNat] with n hn
  have h := Nat.self_le_factorial n
  unfold f
  omega

/-- A minimal idempotent supported above every integer bound. -/
theorem exists_up : ∃ u : DU, MinId u ∧ ∀ b : ℤ, ∀ᶠ x in (raw u : Filter ℤ), b < x := by
  obtain ⟨p, hp⟩ := factorial_filter
  obtain ⟨m, hm⟩ := exists_minId (S := DU) div_right_cont
  let I := Set.range (fun x : DU => x * (m * p))
  have hmul : ∀ a ∈ I, ∀ b ∈ I, a*b ∈ I := by
    rintro a _ _ ⟨t, rfl⟩
    exact ⟨a*t, mul_assoc a t _⟩
  obtain ⟨u, hu, hid⟩ := exists_idempotent_in_compact_subsemigroup div_right_cont I
    (Set.range_nonempty _) (isCompact_range (div_right_cont _)) hmul
  refine ⟨u, minimal_in_translate hm p u hu hid, fun b => ?_⟩
  obtain ⟨t, rfl⟩ := hu
  dsimp only
  rw [← mul_assoc, raw_mul, Ultrafilter.eventually_add]
  refine Eventually.of_forall fun x => ?_
  filter_upwards [hp (b-x)] with y hy
  omega

end Weighted.Ellis

/-! ## Blocks UF -/

namespace Weighted
open Filter
attribute [local instance] Ultrafilter.add

namespace BlockProof

abbrev Tests := ℕ → ℕ → ℤ → Prop

/-- The argument can be signed during the construction. Only completed
paths are evaluated at natural numbers. -/
def update (E : Graph) (U : Tests) (n : ℕ) : Tests :=
  fun e d z => U e d z ∧ ∀ f, E e f → U f d (z + ((f : ℤ) - e) * n)

/-- The sequence is chosen one term at a time. A path ending at the j-th
term is tested against the state immediately before choosing that term. -/
private theorem iterate {k : ℕ} (χ : ℕ → Fin k) (K : Labels k) (D : Finset ℕ)
    (E : Graph) (he : Admissible D E) (P : Tests → Prop)
    (init : P (fun f d z => χ z.toNat = K f d))
    (step : ∀ U, P U → ∀ b : ℕ, ∃ n > b,
      (∀ e ∈ D, U e e ((e : ℤ) * n)) ∧ P (update E U n)) :
    Realizes χ K D E := by
  let State := {U : Tests // P U} × ℕ
  have move : ∀ s : State, ∃ n > s.2,
      (∀ e ∈ D, s.1.val e e ((e : ℤ) * n)) ∧ P (update E s.1.val n) :=
    fun s => step s.1.val s.1.property s.2
  choose f hf using move
  let next (s : State) : State := (⟨update E s.1.val (f s), (hf s).2.2⟩, f s)
  let seq : ℕ → State := Nat.rec (motive := fun _ => State)
    (⟨fun e d z => χ z.toNat = K e d, init⟩, 0) (fun _ s => next s)
  let U (i : ℕ) := (seq i).1.val
  let h (i : ℕ) := f (seq i)
  have hsucc (i : ℕ) : U (i+1) = update E (U i) (h i) := rfl
  have hmono : StrictMono h := strictMono_nat_of_lt_succ fun i => (hf (seq (i+1))).1
  have hpos (i : ℕ) : 0 < h i := (Nat.zero_le _).trans_lt (hf (seq i)).1
  have retain {j i e d : ℕ} {z : ℤ} (hji : j ≤ i) : U i e d z → U j e d z := by
    induction i, hji using Nat.le_induction with
    | base => exact id
    | succ i _ ih =>
      rw [hsucc]
      exact fun ht => ih ht.1
  have hpath {d e x i} (hp : Path D E h d e x i) : U i e d x := by
    induction hp with
    | @start i hd =>
      rw [Nat.cast_mul]
      exact (hf (seq i)).2.1 d hd
    | @step e x i f j _ edge lt ih =>
      have hprev := retain (show j+1 ≤ i from lt) ih
      rw [hsucc] at hprev
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (he.inside edge).2.2.le]
      exact hprev.2 f edge
  refine ⟨h, hmono, hpos, ?_⟩
  intro d e x i hp
  have h0 : χ (x : ℤ).toNat = K e d := retain (Nat.zero_le i) (hpath hp)
  simpa using h0

/-- Apply an equality of the form φ₊p + U = V to a test on V. -/
private theorem transfer (p : Ultrafilter (ℤ × ℤ)) {U V : Ultrafilter ℤ}
    (φ : ℤ × ℤ → ℤ) (h : p.map φ + U = V)
    {A : ℤ → Prop} (hA : ∀ᶠ t in (V : Filter ℤ), A t) :
    ∀ᶠ x in (p : Filter _), ∀ᶠ t in (U : Filter ℤ), A (φ x + t) := by
  rw [← h, Ultrafilter.eventually_add, Ultrafilter.coe_map, Filter.eventually_map] at hA
  exact hA

end BlockProof

/-- The block equations imply the path conclusion without a positivity
assumption on the intermediate row ultrafilters. In a state with shift s
the next term is s+x₂ and the next shift is s+x₁. -/
theorem realizes_blocks_shift {k : ℕ} (χ : ℕ → Fin k) (K : Labels k) (D : Finset ℕ)
    (E : Graph) (he : Admissible D E) (p : Ultrafilter (ℤ × ℤ))
    (W : ℕ → ℕ → Ultrafilter ℤ)
    (hpos : ∀ b : ℤ, ∀ᶠ x in (p : Filter (ℤ × ℤ)), b < x.2)
    (s₀ : ℤ)
    (hcolor : ∀ e ∈ D, ∀ d ∈ D, ∀ᶠ t in (W e d : Filter ℤ), χ ((e:ℤ)*s₀ + t).toNat = K e d)
    (hskip : ∀ e ∈ D, ∀ d ∈ D, (p.map (fun x => (e:ℤ)*x.1)) + W e d = W e d)
    (hedge : ∀ e f, E e f → ∀ d ∈ D,
      p.map (fun x => (e:ℤ)*x.1+((f:ℤ)-e)*x.2) + W e d = W f d)
    (hgate : ∀ e ∈ D, p.map (fun x => (e:ℤ)*x.2) = W e e) : Realizes χ K D E := by
  let P (U : BlockProof.Tests) := ∃ s : ℤ, ∀ e ∈ D, ∀ d ∈ D,
    ∀ᶠ t in (W e d : Filter ℤ), U e d ((e : ℤ)*s + t)
  apply BlockProof.iterate χ K D E he P
  · exact ⟨s₀, hcolor⟩
  rintro U ⟨s, hs⟩ b
  have gate : ∀ᶠ x in (p : Filter (ℤ × ℤ)), ∀ e ∈ D, U e e ((e : ℤ)*(s+x.2)) := by
    refine D.eventually_all.mpr fun e he' => ?_
    have h := hs e he' e he'
    rw [← hgate e he', Ultrafilter.coe_map, Filter.eventually_map] at h
    simpa only [mul_add] using h
  have skip : ∀ᶠ x in (p : Filter (ℤ × ℤ)), ∀ e ∈ D, ∀ d ∈ D,
      ∀ᶠ t in (W e d : Filter ℤ), U e d ((e : ℤ)*(s+x.1) + t) := by
    refine D.eventually_all.mpr fun e he' => D.eventually_all.mpr fun d hd => ?_
    have h := BlockProof.transfer p _ (hskip e he' d hd) (hs e he' d hd)
    simpa only [mul_add, add_assoc] using h
  have edge : ∀ᶠ x in (p : Filter (ℤ × ℤ)), ∀ e ∈ D, ∀ d ∈ D, ∀ f ∈ D, E e f →
      ∀ᶠ t in (W e d : Filter ℤ),
        U f d ((e : ℤ)*(s+x.1) + t + ((f:ℤ)-e)*(s+x.2)) := by
    refine D.eventually_all.mpr fun e _ => D.eventually_all.mpr fun d hd =>
      D.eventually_all.mpr fun f hf => ?_
    by_cases hef : E e f
    · have h := BlockProof.transfer p _ (hedge e f hef d hd) (hs f hf d hd)
      filter_upwards [h] with x hx
      intro _
      filter_upwards [hx] with t ht
      convert ht using 1
      ring
    · exact Eventually.of_forall fun _ h => (hef h).elim
  obtain ⟨x, ⟨⟨hbig, hx⟩, hstay⟩, hgo⟩ :=
    ((((hpos (b-s)).and gate).and skip).and edge).exists
  let n := (s+x.2).toNat
  have hn : (n : ℤ) = s + x.2 := Int.toNat_of_nonneg (by omega)
  refine ⟨n, by omega, fun e he' => ?_, s+x.1, fun e he' d hd => ?_⟩
  · rw [hn]
    exact hx e he'
  · have hf : ∀ᶠ t in (W e d : Filter ℤ), ∀ f ∈ D, E e f →
        U f d ((e : ℤ)*(s+x.1) + t + ((f:ℤ)-e)*(s+x.2)) := by
      refine D.eventually_all.mpr fun f hfd => ?_
      by_cases hef : E e f
      · exact (hgo e he' d hd f hfd hef).mono (fun _ ht _ => ht)
      · exact Eventually.of_forall fun _ h => (hef h).elim
    filter_upwards [hstay e he' d hd, hf] with t ht htf
    refine ⟨ht, fun f hef => ?_⟩
    rw [hn]
    exact htf f (he.inside hef).2.1 hef

/-- The initial shift may be set to zero. -/
theorem realizes_blocks {k : ℕ} (χ : ℕ → Fin k) (K : Labels k) (D : Finset ℕ)
    (E : Graph) (he : Admissible D E) (p : Ultrafilter (ℤ × ℤ))
    (W : ℕ → ℕ → Ultrafilter ℤ)
    (hpos : ∀ b : ℤ, ∀ᶠ x in (p : Filter (ℤ × ℤ)), b < x.2)
    (hcolor : ∀ e ∈ D, ∀ d ∈ D, ∀ᶠ t in (W e d : Filter ℤ), χ t.toNat = K e d)
    (hskip : ∀ e ∈ D, ∀ d ∈ D, (p.map (fun x => (e:ℤ)*x.1)) + W e d = W e d)
    (hedge : ∀ e f, E e f → ∀ d ∈ D,
      p.map (fun x => (e:ℤ)*x.1+((f:ℤ)-e)*x.2) + W e d = W f d)
    (hgate : ∀ e ∈ D, p.map (fun x => (e:ℤ)*x.2) = W e e) : Realizes χ K D E := by
  apply realizes_blocks_shift χ K D E he p W hpos 0 _ hskip hedge hgate
  simpa using hcolor

end Weighted

/-! ## Coordinates -/

namespace Weighted.Ellis
open Filter
attribute [local instance] Ultrafilter.add
noncomputable section

/-- At the unused position zero use v itself, so minimality holds everywhere. -/
def vAt (v : DU) (d : ℕ) : DU := dil (max d 1) v

theorem minAt {v : DU} (hv : MinId v) (d : ℕ) : MinId (vAt v d) :=
  hv.surj _ (dil_surj _ (by omega : 0 < max d 1))

private theorem vAt_pos (v : DU) {d : ℕ} (hd : 0 < d) : vAt v d = dil d v := by
  rw [vAt, max_eq_left hd]

private def diagonalHom : ℤ →+ (ℤ × ℤ) where
  toFun x := (x,x)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem form_diagonal (v : DU) (i j : ℤ) (e : ℕ) (h : i + j = e) :
    form (i,j) (push diagonalHom v) = dil e v := by
  apply raw_injective
  rw [form_raw, raw_push, Ultrafilter.map_map, dil_raw]
  congr 1
  funext x
  change i*x + j*x = (e:ℤ)*x
  rw [← add_mul, h]

private theorem dil_fst (p : DU2) (e : ℕ) :
    (raw p).map (fun x => (e:ℤ)*x.1) = raw (dil e (form (1,0) p)) := by
  rw [dil_raw, form_raw, Ultrafilter.map_map]
  simp [Function.comp_def]

private theorem dil_snd (p : DU2) (e : ℕ) :
    (raw p).map (fun x => (e:ℤ)*x.2) = raw (dil e (form (0,1) p)) := by
  rw [dil_raw, form_raw, Ultrafilter.map_map]
  simp [Function.comp_def]

end
end Weighted.Ellis

/-! ## Words -/

namespace Weighted.Words
open Weighted.Ellis

/-- Nonempty finite products of minimal idempotents. -/
inductive Generated : DU → Prop
  | single {x : DU} (hx : MinId x) : Generated x
  | mul {x y : DU} (hx : Generated x) (hy : Generated y) : Generated (x*y)

end Weighted.Words

namespace Weighted.Words
open Weighted.Ellis
noncomputable section

/-- Positive dilation is an automorphism of the divisible ultrafilters. -/
private def stretch (d : ℕ) : MulAut DU :=
  MulEquiv.ofBijective (dil (max d 1))
    ⟨dil_inj _ (by omega), dil_surj _ (by omega)⟩

private theorem stretch_apply (d : ℕ) (hd : 0 < d) (x : DU) :
    stretch d x = dil d x := by
  change dil (max d 1) x = dil d x
  rw [max_eq_left hd]

private theorem stretch_commutes : (Set.range stretch).Pairwise Commute := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  apply MulEquiv.ext
  intro x
  change dil (max i 1) (dil (max j 1) x) = dil (max j 1) (dil (max i 1) x)
  apply raw_injective
  simp only [dil_raw, Ultrafilter.map_map]
  congr 1
  funext t
  simp only [Function.comp_apply]
  ring

private theorem dilation_group :
    ∃ (G : Type) (_ : CommGroup G) (ρ : G →* MulAut DU) (a : ℕ → G),
      ∀ i : ℕ, 0 < i → ∀ x, ρ (a i) x = dil i x := by
  let H := Subgroup.closure (Set.range stretch)
  let _ : CommGroup H := CommGroup.mk
    (Subgroup.isMulCommutative_closure stretch_commutes).is_comm.comm
  exact ⟨H, inferInstance, H.subtype,
    fun i => ⟨stretch i, Subgroup.subset_closure (Set.mem_range_self i)⟩, stretch_apply⟩

variable {G : Type} [CommGroup G]

/-- The factors correspond to suffix products in decreasing order of length.
Even the empty suffix contributes z. -/
private def suffixes (z : DU) (ρ : G →* MulAut DU) : List G → DU
  | [] => z
  | g :: t => ρ (g*t.prod) z * suffixes z ρ t

private theorem suffix_spec {z : DU} (hz : MinId z) (ρ : G →* MulAut DU)
    (l : List G) :
    Generated (suffixes z ρ l) ∧ suffixes z ρ l * z = suffixes z ρ l ∧
      ρ l.prod z * suffixes z ρ l = suffixes z ρ l := by
  induction l with
  | nil =>
    simp only [suffixes, List.prod_nil, map_one, MulAut.one_apply]
    exact ⟨Generated.single hz, hz.1, hz.1⟩
  | cons g l ih =>
    have hm : MinId (ρ (g*l.prod) z) :=
      hz.surj (ρ (g*l.prod)).toMulHom (ρ (g*l.prod)).surjective
    rw [suffixes, List.prod_cons]
    exact ⟨Generated.mul (Generated.single hm) ih.1, by rw [mul_assoc, ih.2.1],
      by rw [← mul_assoc, hm.1]⟩

private theorem suffix_append {z : DU} (hz : MinId z) (ρ : G →* MulAut DU)
    (l t : List G) :
    suffixes z ρ (l ++ t) = ρ t.prod (suffixes z ρ l) * suffixes z ρ t := by
  induction l with
  | nil =>
    simpa only [List.nil_append, suffixes] using (suffix_spec hz ρ t).2.2.symm
  | cons g l ih =>
    rw [List.cons_append, suffixes, suffixes, ih, List.prod_append, map_mul (ρ t.prod),
      ← mul_assoc g, mul_comm (g*l.prod), map_mul ρ, MulAut.mul_apply, mul_assoc]

/-- A word records successive relative scales. Concatenation dilates the
first word by the product of the second, then appends the second word. -/
theorem word_system {z : DU} (hz : MinId z) :
    ∃ (G : Type) (_ : CommGroup G) (π : FreeMonoid G →* G)
      (a : ℕ → G) (X : FreeMonoid G → DU), Function.Surjective π ∧
      (∀ w, Generated (X w) ∧ X w * z = X w) ∧
      ∀ i j : ℕ, 0 < i → 0 < j → ∀ w y, π y = a i / a j →
        dil j (X (w*y)) = dil i (X w) * dil j (X y) := by
  obtain ⟨H, inst, ρ, a, ha⟩ := dilation_group
  let π : FreeMonoid H →* H := FreeMonoid.lift id
  let X (w : FreeMonoid H) := suffixes z ρ w.toList
  refine ⟨H, inst, π, a, X, ?_, ?_, ?_⟩
  · exact fun g => ⟨FreeMonoid.of g, FreeMonoid.lift_eval_of id g⟩
  · intro w
    have h := suffix_spec hz ρ w.toList
    exact ⟨h.1, h.2.1⟩
  · intro i j hi hj w y hy
    have hratio : a j * y.toList.prod = a i := by
      have h : y.toList.prod = π y := by simp [π, FreeMonoid.lift_apply]
      rw [h, hy, mul_div_cancel]
    have happ : X (w*y) = ρ y.toList.prod (X w) * X y := by
      unfold X
      rw [FreeMonoid.toList_mul, suffix_append hz]
    rw [happ, map_mul, ← ha j hj (ρ y.toList.prod (X w)), ← MulAut.mul_apply,
      ← map_mul, hratio, ha i hi]

end
end Weighted.Words

/-! ## Suffix -/

namespace Weighted.Words
open Weighted.Ellis

def Suf (v z : DU) (n : ℕ) (t : DU) : Prop :=
  Generated t ∧ z*t=t ∧ t*dil n v=t

end Weighted.Words

namespace Weighted.Words
open Weighted.Ellis

theorem base_suf {v z : DU} (hv : MinId v) (hz : MinId z) :
    ∃ t, Suf v z 1 t := by
  have hm := hv.surj _ (dil_surj 1 (by decide))
  exact ⟨z * dil 1 v, Generated.mul (Generated.single hz) (Generated.single hm),
    by rw [← mul_assoc, hz.1], by rw [mul_assoc, hm.1]⟩

private theorem generated_aut (φ : MulAut DU) {x : DU} (h : Generated x) :
    Generated (φ x) := by
  induction h with
  | single hx => exact Generated.single (hx.surj φ.toMulHom φ.surjective)
  | mul _ _ hx hy => rw [map_mul]; exact hx.mul hy

private theorem generated_dilate {x : DU} (h : Generated x) {i : ℕ} (hi : 0 < i) :
    Generated (dil i x) :=
  generated_aut (MulEquiv.ofBijective (dil i) ⟨dil_inj i hi, dil_surj i hi⟩) h

private theorem dil_switch (i j : ℕ) (x : DU) :
    dil i (dil j x) = dil j (dil i x) := by
  apply raw_injective
  simp only [dil_raw, Ultrafilter.map_map]
  congr 1
  funext t
  simp only [Function.comp_apply]
  ring

/-- Transport a suffix from scale i to scale j. The new suffix depends
only on the added word factor and the old suffix. -/
theorem extend_suf {v z : DU} (hz : MinId z) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    ∃ T : DU → DU → DU, ∀ (Y t : DU), Generated Y → Suf v z i t →
      Suf v z j (T Y t) ∧ ∀ p p' q : DU, dil j p = dil i p' * dil j Y →
        dil i q = p*t → p'*z=p' → dil j q = p' * T Y t := by
  let F := MulEquiv.ofBijective (dil i) ⟨dil_inj i hi, dil_surj i hi⟩
  let T (Y t : DU) := F.symm (dil i z * dil j Y * dil j t)
  refine ⟨T, ?_⟩
  rintro Y t hY ⟨ht, _, htv⟩
  have hT : dil i (T Y t) = dil i z * dil j Y * dil j t := F.apply_symm_apply _
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact generated_aut F.symm (((generated_dilate (Generated.single hz) hi).mul
      (generated_dilate hY hj)).mul (generated_dilate ht hj))
  · apply dil_inj i hi
    rw [map_mul, hT, ← mul_assoc, ← mul_assoc, ← map_mul, hz.1]
  · apply dil_inj i hi
    rw [map_mul, hT, dil_switch i j v, mul_assoc, ← map_mul, htv]
  · intro p p' q hp hq hz'
    apply dil_inj i hi
    rw [dil_switch i j q, hq, map_mul, hp, map_mul, hT]
    rw [← mul_assoc (dil i p'), ← mul_assoc (dil i p'), ← map_mul, hz']

end Weighted.Words

/-! ## Product Edges -/

namespace Weighted.Words
open Weighted.Ellis

private def Backward (x y a : DU) : Prop :=
  ∃ r, Generated r ∧ y * r = r ∧ r * x = r ∧ a * r = x ∧ r * a = y

private theorem backward_pair {x y : DU} (hx : MinId x) (hy : MinId y) :
    Backward x y (x*y) := by
  obtain ⟨hc,hyc,hcy,hxc,hcx⟩ := corner_spec hy hx
  exact ⟨corner hy hx, .single hc, hyc, hcx,
    by rw [mul_assoc,hyc,hxc], by rw [← mul_assoc,hcx,hcy]⟩

private theorem backward_comp {x y z a b : DU} (ha : Backward x z a)
    (hb : Backward z y b) (haz : a * z = a) (hzb : z * b = b) :
    Backward x y (a*b) := by
  obtain ⟨s,hs,_,hsx,has,hsa⟩ := ha
  obtain ⟨t,ht,hyt,_,hbt,htb⟩ := hb
  exact ⟨t*s, .mul ht hs, by rw [← mul_assoc,hyt], by rw [mul_assoc,hsx],
    by rw [← mul_assoc,mul_assoc a b t,hbt,haz,has],
    by rw [mul_assoc,← mul_assoc s a b,hsa,hzb,htb]⟩

private theorem left_anchor {t : DU} (ht : Generated t) :
    ∃ z, MinId z ∧ z * t = t := by
  induction ht with
  | single hx => exact ⟨_,hx,hx.1⟩
  | mul _ _ ih _ =>
    obtain ⟨z,hz,hzt⟩ := ih
    exact ⟨z,hz,by rw [← mul_assoc,hzt]⟩

/-- Products can be reversed between any two minimal idempotents.
A step x*y has inverse corner hy hx, so the inverse remains a word. -/
theorem reverse_prod {x y t : DU} (hx : MinId x) (hy : MinId y) (ht : Generated t) :
    ∃ r, Generated r ∧ y*r*x=r ∧ (x*t*y)*r=x ∧ r*(x*t*y)=y := by
  have back : Backward x y (x*t*y) := by
    induction ht generalizing x y with
    | @single z hz =>
      have hb := backward_comp (backward_pair hx hz) (backward_pair hz hy)
        (by rw [mul_assoc,hz.1]) (by rw [← mul_assoc,hz.1])
      rwa [← mul_assoc,mul_assoc x z z,hz.1] at hb
    | @mul u v _ hv ihu ihv =>
      obtain ⟨z,hz,hzv⟩ := left_anchor hv
      have hb := backward_comp (ihu hx hz) (ihv hz hy)
        (by rw [mul_assoc,hz.1]) (by rw [← mul_assoc,← mul_assoc,hz.1])
      rwa [hzv,← mul_assoc,mul_assoc (x*u) z v,hzv,mul_assoc x u v] at hb
  obtain ⟨r,hr,hyr,hrx,h₁,h₂⟩ := back
  exact ⟨r,hr,by rw [hyr,hrx],h₁,h₂⟩

end Weighted.Words

namespace Weighted.Words
open Weighted.Ellis

variable {S I : Type} [Semigroup S] [Fintype I]

/-- Isolate one coordinate and append one minimal idempotent at a time.
This realizes an arbitrary finite nonempty word on every selected coordinate. -/
private theorem parallel_words (h : S) (hh : MinId h) (π : I → S →ₙ* DU)
    (hp : ∀ i, Function.Surjective (π i))
    (hs : ∀ i j, j ≠ i → ∀ E : DU, ∃ a : S, π i a = E ∧
      ∀ x : DU, π j a * x = x ∧ x * π j a = x)
    (s : Finset I) (e f : I → DU) (he : ∀ i, MinId (e i)) (hf : ∀ i, MinId (f i))
    (w : I → DU) (hw : ∀ i ∈ s, Generated (w i)) :
    ∃ g : S, (∀ i ∉ s, π i g = π i h) ∧
      ∀ i ∈ s, f i * π i g * e i = f i * w i * e i := by
  classical
  have single (i : I) (his : i ∈ s) : ∃ g : S, h*g = g ∧ g*h = g ∧
      (∀ j, j ≠ i → π j g = π j h) ∧ f i * π i g * e i = f i * w i * e i := by
    let P (g : S) := ∀ j, j ≠ i → π j g = π j h
    have pm (x y : S) (hx : P x) (hy : P y) : P (x*y) := by
      intro j hj
      rw [map_mul,hx j hj,hy j hj,← map_mul,hh.1]
    have pinv (x y : S) (hy : h*y=y) (_ : y*h=y) (hxy : x*y=h) (_ : y*x=h)
        (hx : P x) : P y := by
      intro j hj
      calc
        π j y = π j (h*y) := by rw [hy]
        _ = π j h := by rw [map_mul,← hx j hj,← map_mul,hxy,hx j hj]
    let realizes (x y w : DU) :=
      ∃ g : S, h*g=g ∧ g*h=g ∧ P g ∧ x * π i g * y = w
    have pair {x y : DU} (hx : MinId x) (hy : MinId y) : realizes x y (x*y) := by
      have hc := corner_spec hy hy
      have hid : corner hy hy = y := hc.2.1.symm.trans hc.2.2.2.1
      obtain ⟨u,h₁,h₂,pu,hu⟩ :=
        adjust h hh (π i) (hp i) P (fun _ _ => rfl) pm pinv
          (fun E hE => isolate h hh π i E hE (fun j hj => hs i j hj E) (hp i E))
          hy hx hy
      rw [hid] at hu
      exact ⟨u,h₁,h₂,pu,hu⟩
    have extend {x y t w : DU} (hy : MinId y) (ht : MinId t)
        (hxy : realizes x y w) : realizes x t (w*t) := by
      obtain ⟨u,hu,hu',pu,hxy'⟩ := hxy
      obtain ⟨v,hv,hv',pv,hyt⟩ := pair hy ht
      obtain ⟨d,_,_,hd,pd⟩ :=
        isolate h hh π i y hy.1 (fun j hj => hs i j hj y) (hp i y)
      refine ⟨u*d*v, by rw [← mul_assoc,← mul_assoc,hu], by rw [mul_assoc,hv'],
        pm _ _ (pm _ _ pu pd) pv,?_⟩
      have huπ : π i u * π i h = π i u := by rw [← map_mul,hu']
      have hvπ : π i h * π i v = π i v := by rw [← map_mul,hv]
      have hdπ : π i (u*d*v) = π i u * y * π i v := by
        rw [map_mul,map_mul,hd,← mul_assoc,← mul_assoc,huπ,mul_assoc _ (π i h),hvπ]
      calc
        x * π i (u*d*v) * t = x * π i u * (y * π i v * t) := by
          rw [hdπ]; simp only [mul_assoc]
        _ = w*t := by rw [hyt,← mul_assoc,hxy']
    have append_word {t : DU} (ht : Generated t) {x y u : DU} (hy : MinId y)
        (hxy : realizes x y u) : ∃ z, MinId z ∧ realizes x z (u*t) := by
      induction ht generalizing y u with
      | single ht => exact ⟨_,ht,extend hy ht hxy⟩
      | mul _ _ ih₁ ih₂ =>
        obtain ⟨z,hz,hxz⟩ := ih₁ hy hxy
        rw [← mul_assoc]
        exact ih₂ hz hxz
    have start : realizes (f i) (f i) (f i) := by
      have hu := pair (hf i) (hf i)
      rwa [(hf i).1] at hu
    obtain ⟨z,hz,hz'⟩ := append_word (hw i his) (hf i) start
    exact extend hz (he i) hz'
  have build (A : Finset I) (hA : A ⊆ s) :
      ∃ g : S, h*g = g ∧ g*h = g ∧ (∀ i ∉ A, π i g = π i h) ∧
      ∀ i ∈ A, f i * π i g * e i = f i * w i * e i := by
    induction A using Finset.induction_on with
    | empty => exact ⟨h,hh.1,hh.1,fun _ _ => rfl,by simp⟩
    | @insert i A hi ih =>
      obtain ⟨g,hg,hg',hrest,hgood⟩ := ih (fun _ hj => hA (Finset.mem_insert_of_mem hj))
      obtain ⟨a,ha,ha',hfix,hnew⟩ := single i (hA (Finset.mem_insert_self _ _))
      have old (j : I) (hj : j ≠ i) : π j (g*a) = π j g := by
        rw [map_mul,hfix j hj,← map_mul]
        exact congrArg (π j) hg'
      refine ⟨g*a,by rw [← mul_assoc,hg],by rw [mul_assoc,ha'],?_,?_⟩
      · intro j hj
        simp only [Finset.mem_insert,not_or] at hj
        exact (old j hj.1).trans (hrest j hj.2)
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [map_mul,hrest _ hi,← map_mul,ha]
          exact hnew
        · rw [old j (fun h => hi (h ▸ hj))]
          exact hgood j hj
  obtain ⟨g,_,_,hrest,hgood⟩ := build s (Finset.Subset.refl _)
  exact ⟨g,hrest,hgood⟩

end Weighted.Words

namespace Weighted.Words
open Weighted.Ellis Finset

/-- Prescribe a separately chosen product at each edge, keeping the two
coordinate projections fixed. -/
theorem product_edges (D : Finset ℕ) (E : Graph) (ha : Admissible D E) (h : DU2)
    (hh : MinId h) (v : ℕ → DU) (hv : ∀ i, MinId (v i))
    (w : ℕ → ℕ → DU) (hw : ∀ e f, E e f → Generated (w e f)) :
    ∃ g : DU2, form (1,0) g = form (1,0) h ∧ form (0,1) g = form (0,1) h ∧
      ∀ e f, E e f → v f * form (e,(f:ℤ)-e) g * v e = v f * w e f * v e := by
  classical
  let F := (D ×ˢ D).filter (fun p => E p.1 p.2)
  let I := Option (Option ↥F)
  let d : I → ℤ × ℤ
    | none => (1,0)
    | some none => (0,1)
    | some (some p) => (p.val.1, (p.val.2 : ℤ) - p.val.1)
  let π (i : I) := form (d i)
  have hedge (p : ↥F) : E p.val.1 p.val.2 := (mem_filter.mp p.property).2
  have he (p : ↥F) : (0:ℤ) < p.val.1 := by
    exact_mod_cast ha.pos _ (ha.inside (hedge p)).1
  have hf (p : ↥F) : (p.val.1:ℤ) < p.val.2 := by
    exact_mod_cast (ha.inside (hedge p)).2.2
  have hp (i : I) : Function.Surjective (π i) := by
    apply form_surj
    rcases i with _ | (_ | p)
    · simp [d]
    · simp [d]
    · intro hzero
      exact (ne_of_gt (he p)) (congrArg Prod.fst hzero)
  have hdet (i j : I) (hne : j ≠ i) : (d i).1 * (d j).2 ≠ (d i).2 * (d j).1 := by
    rcases i with _ | (_ | p) <;> rcases j with _ | (_ | q)
    · exact (hne rfl).elim
    · simp [d]
    · simpa [d] using (sub_pos.mpr (hf q)).ne'
    · simp [d]
    · exact (hne rfl).elim
    · simpa [d] using (he q).ne
    · simpa [d] using (sub_pos.mpr (hf p)).ne
    · simpa [d] using (he p).ne'
    · intro heq
      change (p.val.1:ℤ) * ((q.val.2:ℤ) - q.val.1) =
        ((p.val.2:ℤ) - p.val.1) * q.val.1 at heq
      have hcross : q.val.2 * p.val.1 = p.val.2 * q.val.1 := by
        have ht : (q.val.2:ℤ) * p.val.1 = (p.val.2:ℤ) * q.val.1 := by nlinarith
        exact_mod_cast ht
      obtain ⟨heq₁, heq₂⟩ := ha.unique (hedge q) (hedge p) hcross
      have hqp : q = p := Subtype.ext (Prod.ext heq₁ heq₂)
      exact hne (by rw [hqp])
  let s : Finset I := univ.image (fun p : ↥F => some (some p))
  let coords : I → ℕ × ℕ
    | some (some p) => p.val
    | _ => (0,0)
  have gen : ∀ i ∈ s, Generated (w (coords i).1 (coords i).2) := by
    intro i hi
    obtain ⟨p, _, rfl⟩ := mem_image.mp hi
    exact hw _ _ (hedge p)
  obtain ⟨g, hfix, hgood⟩ := parallel_words h hh π hp
    (fun i j hji => form_sep _ _ (hdet i j hji)) s
    (fun i => v (coords i).1) (fun i => v (coords i).2)
    (fun _ => hv _) (fun _ => hv _) (fun i => w (coords i).1 (coords i).2) gen
  refine ⟨g, hfix none (by simp [s]), hfix (some none) (by
    intro hm
    obtain ⟨p, _, heq⟩ := mem_image.mp hm
    cases heq), ?_⟩
  intro e f hef
  obtain ⟨heD, hfD, _⟩ := ha.inside hef
  let p : ↥F := ⟨(e,f), mem_filter.mpr ⟨mem_product.mpr ⟨heD,hfD⟩, hef⟩⟩
  exact hgood (some (some p)) (mem_image.mpr ⟨p, mem_univ _, rfl⟩)

end Weighted.Words

/-! ## Factor -/

namespace Weighted.Words
open Weighted.Ellis Filter
attribute [local instance] Ultrafilter.add

/-- If the dilates of q factor into prefixes and suffixes, the mixed
colours of the prefixes and suffixes realize every graph in the square.
The inverse words R turn an edge from e to f into a change of prefix. -/
theorem square_of_factor {k : ℕ} (χ : ℕ → Fin k) (K : Labels k) (N : ℕ)
    {v u z : DU} (hv : MinId v) (hu : MinId u) (hz : MinId z)
    (hpos : ∀ b : ℤ, ∀ᶠ x in (raw u : Filter ℤ), b < x)
    (P T : ℕ → DU)
    (hP : ∀ i ∈ Finset.Icc 1 N, P i * z = P i)
    (ht : ∀ i ∈ Finset.Icc 1 N, Suf v z i (T i))
    (q : DU) (hq : ∀ i ∈ Finset.Icc 1 N, dil i q = P i * T i)
    (hc : ∀ e ∈ Finset.Icc 1 N, ∀ d ∈ Finset.Icc 1 N,
      ∀ᶠ t in (raw (P e * T d * dil d u) : Filter ℤ), χ t.toNat = K e d) :
    K ∈ square χ N := by
  intro D E hD ha
  have rev : ∀ i ∈ D, ∃ r, Generated r ∧ dil i v * r = r ∧ r * z = r ∧
      T i * r = z ∧ r * T i = dil i v := by
    intro i hi
    obtain ⟨hgen,hzT,hTv⟩ := ht i (hD hi)
    have hvi : MinId (dil i v) := hv.surj _ (dil_surj i (ha.pos i hi))
    obtain ⟨r,hr,hrev,htr,hrt⟩ := reverse_prod hz hvi hgen
    rw [hzT,hTv] at htr hrt
    refine ⟨r,hr,?_,?_,htr,hrt⟩
    · calc
        dil i v * r = dil i v * (dil i v * r * z) := by rw [hrev]
        _ = r := by rw [← mul_assoc, ← mul_assoc, hvi.1, hrev]
    · calc
        r * z = dil i v * r * z * z := by rw [hrev]
        _ = r := by rw [mul_assoc, hz.1, hrev]
  choose! R hgen hVR hRz hTR hRT using rev
  obtain ⟨h, hh, hh₁, hh₂⟩ := lift_pair hv hu
  obtain ⟨g, hg₁, hg₂, hg⟩ := product_edges D E ha h hh (vAt v) (minAt hv)
    (fun e f => R f * T e) (fun e f hef =>
      .mul (hgen f (ha.inside hef).2.1) (ht e (hD (ha.inside hef).1)).1)
  let p := push diagonalHom v * g
  have hdil1 : dil 1 v = v := by
    apply raw_injective
    rw [dil_raw]
    simp
  have h₁ : form (1,0) p = v := by
    unfold p
    rw [map_mul, hg₁, hh₁, form_diagonal _ _ _ 1 (by norm_num)]
    rw [hdil1, hv.1]
  have h₂ : form (0,1) p = v*u := by
    unfold p
    rw [map_mul, hg₂, hh₂, form_diagonal _ _ _ 1 (by norm_num)]
    rw [hdil1]
  let W (e d : ℕ) := R e * T d * dil d u
  have hshift : ∀ᶠ s in (raw q : Filter ℤ), ∀ e ∈ D, ∀ d ∈ D,
      ∀ᶠ t in (raw (W e d) : Filter ℤ), χ ((e:ℤ)*s + t).toNat = K e d := by
    refine D.eventually_all.mpr fun e he => D.eventually_all.mpr fun d hd => ?_
    have htest := hc e (hD he) d (hD hd)
    have heq : dil e q * W e d = P e * T d * dil d u := by
      unfold W
      rw [hq e (hD he), ← mul_assoc, ← mul_assoc, mul_assoc (P e) (T e),
        hTR e he, hP _ (hD he)]
    rw [← heq, raw_mul, Ultrafilter.eventually_add, dil_raw, Ultrafilter.coe_map,
      eventually_map] at htest
    exact htest
  obtain ⟨s₀, hs₀⟩ := hshift.exists
  apply realizes_blocks_shift χ K D E ha (raw p) (fun e d => raw (W e d)) _ s₀ hs₀
  · intro e he d _
    rw [dil_fst, h₁, ← raw_mul]
    unfold W
    rw [← mul_assoc, ← mul_assoc, hVR e he]
  · intro e f hef d _
    obtain ⟨he, hf, _⟩ := ha.inside hef
    have heq : form (e, (f:ℤ)-e) p * R e = R f := by
      have htarget := hg e f hef
      rw [vAt_pos v (ha.pos _ he), vAt_pos v (ha.pos _ hf)] at htarget
      unfold p
      rw [map_mul, form_diagonal _ _ _ f (by omega)]
      calc
        _ = dil f v * form (e,(f:ℤ)-e) g * dil e v * R e := by
          rw [mul_assoc _ (dil e v), hVR e he]
        _ = R f := by
          rw [htarget, mul_assoc _ (dil e v), hVR e he, ← mul_assoc (dil f v),
            hVR f hf, mul_assoc, hTR e he, hRz f hf]
    change raw (form (e,(f:ℤ)-e) p) + raw (W e d) = raw (W f d)
    rw [← raw_mul]
    unfold W
    rw [← mul_assoc, ← mul_assoc, heq]
  · intro e he
    rw [dil_snd, h₂, map_mul]
    unfold W
    rw [hRT e he]
  · intro b
    have hu' : ∀ᶠ t in (raw (v*u) : Filter ℤ), b < t := by
      rw [raw_mul, Ultrafilter.eventually_add]
      refine Eventually.of_forall fun x => ?_
      filter_upwards [hpos (b-x)] with y hy
      omega
    rw [← h₂, form_raw, Ultrafilter.coe_map, eventually_map] at hu'
    simpa using hu'

end Weighted.Words

/-! ## Mean -/

namespace Weighted.Words
noncomputable section
abbrev I := Set.Icc (0:ℝ) 1
def mid (a b : I) : I := ⟨(a.val+b.val)/2,by constructor <;> linarith [a.property.1,a.property.2,b.property.1,b.property.2]⟩
def FMean (A : Type) := ↥{m : (A → I) → I | (∀ c : I, m (fun _ => c) = c) ∧
  ∀ f g : A → I, m (fun x => mid (f x) (g x)) = mid (m f) (m g)}
namespace FMean
variable {A : Type}
instance : TopologicalSpace (FMean A) := by unfold FMean; infer_instance
theorem cm : Continuous (fun v : I × I => mid v.1 v.2) :=
  Continuous.subtype_mk ((continuous_fst.subtypeVal.add continuous_snd.subtypeVal).div_const _) _
instance : CompactSpace (FMean A) := by
  unfold FMean
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun c => isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_iInter fun f => isClosed_iInter fun g =>
      isClosed_eq (continuous_apply _) (cm.comp (f := fun x : (A → I) → I => (x f,x g)) ((continuous_apply f).prodMk (continuous_apply g))))
instance : T2Space (FMean A) := by unfold FMean; infer_instance
instance : FunLike (FMean A) (A → I) I where
  coe M := M.val
  coe_injective _ _ h := Subtype.ext h
theorem const (M : FMean A) (c : I) : M (fun _ => c) = c := M.property.1 c
theorem preserve (M : FMean A) (f g : A → I) : M (fun x => mid (f x) (g x)) = mid (M f) (M g) := M.property.2 f g
def blend (M N : FMean A) : FMean A :=
  ⟨fun f => mid (M f) (N f),by
    constructor
    · intro c
      dsimp only
      rw [M.const,N.const]
      apply Subtype.ext
      change (c.val+c.val)/2=c.val
      ring
    · intro f g
      dsimp only
      rw [M.preserve,N.preserve]
      apply Subtype.ext
      simp only [mid]
      ring⟩
theorem blend_apply (M N : FMean A) (f : A → I) : blend M N f = mid (M f) (N f) := rfl
def point (x : A) : FMean A := ⟨fun f => f x,fun _ => rfl,fun _ _ => rfl⟩
theorem point_apply (x : A) (f : A → I) : point x f = f x := rfl
variable {B : Type}
def bind (M : FMean A) (N : A → FMean B) : FMean B :=
  ⟨fun f => M (fun x => N x f), by
    constructor
    · intro c
      simp only [FMean.const]
    · intro f g
      simp only [FMean.preserve]⟩
theorem bind_apply (M : FMean A) (N : A → FMean B) (f : B → I) :
    M.bind N f = M (fun x => N x f) := rfl
def map (M : FMean A) (g : A → B) : FMean B := M.bind (fun x => point (g x))
theorem map_apply (M : FMean A) (g : A → B) (f : B → I) :
    M.map g f = M (fun x => f (g x)) := rfl
variable [Semigroup A]
instance : Mul (FMean A) where
  mul M N := ⟨fun f => M (fun x => N (fun y => f (x*y))),by
    constructor
    · intro c
      simp only [N.const,M.const]
    · intro f g
      have he : (fun x => N (fun y => mid (f (x*y)) (g (x*y)))) =
          (fun x => mid (N (fun y => f (x*y))) (N (fun y => g (x*y)))) :=
        funext fun x => N.property.2 _ _
      dsimp only
      rw [he]
      exact M.property.2 _ _⟩
theorem mul_apply (M N : FMean A) (f : A → I) : (M*N) f = M (fun x => N (fun y => f (x*y))) := rfl
instance : Semigroup (FMean A) where
  mul_assoc x y z := by
    apply DFunLike.ext
    intro f
    simp only [FMean.mul_apply,mul_assoc]
theorem right_cont (M : FMean A) : Continuous (fun N => N * M) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun f => (continuous_apply _).comp continuous_subtypeVal
omit [Semigroup A] in
theorem mid (M : FMean A) (f g : A → I) : M (fun x => Words.mid (f x) (g x)) = Words.mid (M f) (M g) := M.preserve _ _
end FMean
open scoped Classical
def bit (p : Prop) : I := ⟨if p then 1 else 0, by split <;> constructor <;> norm_num⟩
end
end Weighted.Words

/-! ## Stationary -/

namespace Weighted.Words
open FMean

variable {A : Type}

/-- Continuity of a single real coordinate of the mean. -/
private theorem real_coord (f : A → I) : Continuous (fun x : FMean A => (x f).val) :=
  continuous_subtypeVal.comp ((continuous_apply f).comp continuous_subtypeVal)

/-- Dyadic Cesàro averages give a fixed point. All operations on means
used in the averages are midpoints and right multiplication. -/
theorem fixed_mul [Semigroup A] {C : Set (FMean A)} (hne : C.Nonempty) (hc : IsClosed C)
    (hm : ∀ x ∈ C, ∀ y ∈ C, blend x y ∈ C) (n : FMean A)
    (ht : ∀ x ∈ C, x*n ∈ C) : ∃ x ∈ C, x*n = x := by
  obtain ⟨x,hx⟩ := hne
  have avg (m : ℕ) : ∃ y ∈ C, ∃ r : FMean A, (∀ t ∈ C, t*r ∈ C) ∧ r*n = n*r ∧
      ∀ f : A → I, ((y*n) f).val - (y f).val =
        (1/2 : ℝ)^m * (((x*r) f).val - (x f).val) := by
    induction m with
    | zero => exact ⟨x,hx,n,ht,rfl,by simp⟩
    | succ m ih =>
      obtain ⟨y,hy,r,hr,he,hf⟩ := ih
      refine ⟨blend y (y*r),hm y hy _ (hr _ hy),r*r,?_,?_,?_⟩
      · intro t ht'
        rw [← mul_assoc]
        exact hr _ (hr _ ht')
      · rw [mul_assoc,he,← mul_assoc,he,mul_assoc]
      · intro f
        have hf' := hf (fun a => r (fun b => f (a*b)))
        change ((y*n*r) f).val - ((y*r) f).val =
          (1/2 : ℝ)^m * (((x*r*r) f).val - ((x*r) f).val) at hf'
        rw [mul_assoc y, ← he, ← mul_assoc y] at hf'
        change (((y*n) f).val + ((y*r*n) f).val)/2 - ((y f).val + ((y*r) f).val)/2 = _
        rw [pow_succ, ← mul_assoc x]
        linarith [hf f]
  let B (m : ℕ) := C ∩ ⋂ f : A → I,
      {y : FMean A | |((y*n) f).val - (y f).val| ≤ (1/2 : ℝ)^m}
  have hcl (m : ℕ) : IsClosed (B m) := hc.inter (isClosed_iInter fun f =>
    isClosed_le (((real_coord f).comp (right_cont n)).sub (real_coord f)).abs continuous_const)
  have hne (m : ℕ) : (B m).Nonempty := by
    obtain ⟨y,hy,r,_,_,hf⟩ := avg m
    refine ⟨y,hy,Set.mem_iInter.mpr fun f => ?_⟩
    change |((y*n) f).val - (y f).val| ≤ (1/2 : ℝ)^m
    rw [hf,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^m)]
    apply mul_le_of_le_one_right (by positivity)
    apply abs_sub_le_iff.mpr
    exact ⟨(sub_le_self _ (x f).2.1).trans ((x*r) f).2.2,
      (sub_le_self _ ((x*r) f).2.1).trans (x f).2.2⟩
  have hmono (m : ℕ) : B (m+1) ⊆ B m := by
    rintro y ⟨hy,hf⟩
    refine ⟨hy,Set.mem_iInter.mpr fun f => ?_⟩
    exact le_trans (Set.mem_iInter.mp hf f)
      (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num) (Nat.le_succ m))
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    B hmono hne (hcl 0).isCompact hcl
  refine ⟨y,(Set.mem_iInter.mp hy 0).1,DFunLike.ext _ _ fun f => Subtype.ext ?_⟩
  by_contra hn
  obtain ⟨m,hlt⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr hn))
    (by norm_num : (1/2 : ℝ) < 1)
  exact hlt.not_ge (Set.mem_iInter.mp (Set.mem_iInter.mp hy m).2 f)

/-- Localization at the group identity. The compact midpoint-closed left
ideal is taken inside B, with multiplication only by elements of B. -/
private theorem absorbing [Semigroup A] (B : Set (FMean A))
    (hB : B.Nonempty) (hcl : IsClosed B)
    (hb : ∀ x ∈ B, ∀ y ∈ B, blend x y ∈ B)
    (hm : ∀ x ∈ B, ∀ y ∈ B, x * y ∈ B) :
    ∃ n ∈ B, n*n = n ∧ ∀ p ∈ B, n*(p*n) = n := by
  let L : Set (Set (FMean A)) := {K | K.Nonempty ∧ IsClosed K ∧ K ⊆ B ∧
    (∀ x ∈ K, ∀ y ∈ K, blend x y ∈ K) ∧ (∀ x ∈ B, ∀ y ∈ K, x*y ∈ K)}
  have htop : B ∈ L := ⟨hB,hcl,Set.Subset.rfl,hb,hm⟩
  have hchain : ∀ C ⊆ L, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ K ∈ L, ∀ J ∈ C, K ⊆ J := by
    intro C hc hlin hn
    have : Nonempty C := hn.to_subtype
    have hd : DirectedOn (· ⊇ ·) C := by
      intro A hA B hB
      rcases hlin.total hA hB with h | h
      · exact ⟨A,hA,Set.Subset.rfl,h⟩
      · exact ⟨B,hB,h,Set.Subset.rfl⟩
    have hclosed : ∀ J ∈ C, IsClosed J := fun _ h => (hc h).2.1
    have hne : (⋂₀ C).Nonempty :=
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hd
        (fun _ h => (hc h).1) (fun J h => (hclosed J h).isCompact) hclosed
    obtain ⟨K,hK⟩ := hn
    refine ⟨⋂₀ C, ⟨hne, isClosed_sInter hclosed,
      (Set.sInter_subset_of_mem hK).trans (hc hK).2.2.1,?_,?_⟩,
      fun _ h => Set.sInter_subset_of_mem h⟩
    · intro x hx y hy
      exact Set.mem_sInter.mpr fun J h => (hc h).2.2.2.1 _ (Set.mem_sInter.mp hx J h)
        _ (Set.mem_sInter.mp hy J h)
    · intro x hx y hy
      exact Set.mem_sInter.mpr fun J h => (hc h).2.2.2.2 x hx _ (Set.mem_sInter.mp hy J h)
  obtain ⟨K,_,hmin⟩ := zorn_superset_nonempty L hchain B htop
  obtain ⟨hne,hc,hs,hl,hi⟩ := hmin.1
  have left (p : FMean A) (hp : p ∈ K) : ∀ n ∈ K, n*p = n := by
    let D := K ∩ {t : FMean A | t*p = t}
    obtain ⟨r,hr,he⟩ := fixed_mul hne hc hl p (fun x hx => hi x (hs hx) p hp)
    have hd : D ∈ L := by
      refine ⟨⟨r,hr,he⟩,hc.inter (isClosed_eq (right_cont p) continuous_id),
        Set.inter_subset_left.trans hs,?_,?_⟩
      · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
        refine ⟨hl _ hx _ hy,?_⟩
        change x*p=x at hx'
        change y*p=y at hy'
        change blend x y * p = blend x y
        have eq : blend x y * p = blend (x*p) (y*p) := by
          apply DFunLike.ext
          intro f
          rfl
        rw [eq,hx',hy']
      · rintro x hx y ⟨hy,hy'⟩
        refine ⟨hi x hx y hy,?_⟩
        change y*p = y at hy'
        change x*y*p = x*y
        rw [mul_assoc,hy']
    exact fun n hn => (hmin.le_of_le hd Set.inter_subset_left hn).2
  obtain ⟨n,hn⟩ := hne
  exact ⟨n,hs hn,left n hn n hn,fun p hp => left _ (hi p hp n hn) n hn⟩

/-- Lift every group element to a mean concentrated on its fibre. A single
mean n over the identity is used on both sides of each point mass. The
products are independent of the choice of representatives because every
product over the identity collapses back to n. -/
theorem lift_group {A G : Type} [Monoid A] [CommGroup G] (π : A →* G)
    (hp : Function.Surjective π) :
    ∃ s : G → FMean A, (∀ a b, s a * s b = s (a*b)) ∧
      (∀ a (f g : A → I), (∀ x, π x = a → f x = g x) → s a f = s a g) := by
  let X (a : G) : Set (FMean A) :=
    {M | ∀ f g : A → I, (∀ x, π x = a → f x = g x) → M f = M g}
  have hclosed (a : G) : IsClosed (X a) := by
    have cont (f : A → I) : Continuous (fun M : FMean A => M f) :=
      (continuous_apply f).comp continuous_subtypeVal
    simp only [X,Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun g =>
      isClosed_iInter fun _ => isClosed_eq (cont f) (cont g)
  have hblend (a : G) (M : FMean A) (hM : M ∈ X a) (N : FMean A) (hN : N ∈ X a) :
      blend M N ∈ X a := by
    intro f g h
    rw [blend_apply,blend_apply,hM f g h,hN f g h]
  have hmul {a b : G} {M N : FMean A} (hM : M ∈ X a) (hN : N ∈ X b) :
      M*N ∈ X (a*b) := by
    intro f g h
    rw [FMean.mul_apply,FMean.mul_apply]
    refine hM _ _ fun x hx => hN _ _ fun y hy => h _ ?_
    rw [map_mul,hx,hy]
  choose p hπ using hp
  have hpt (a : G) : point (p a) ∈ X a := by
    intro f g h
    rw [point_apply,point_apply]
    exact h (p a) (hπ a)
  obtain ⟨n,hn,hnn,habs⟩ := absorbing (X 1) ⟨_,hpt 1⟩ (hclosed 1) (hblend 1)
    (fun _ hx _ hy => by simpa using hmul hx hy)
  let s (a : G) := n * point (p a) * n
  have hs (a : G) : s a ∈ X a := by simpa [s] using hmul (hmul hn (hpt a)) hn
  have hl (a : G) : n * s a = s a := by
    unfold s
    rw [← mul_assoc,← mul_assoc,hnn]
  have hr (a : G) : s a * n = s a := by
    unfold s
    rw [mul_assoc,hnn]
  have unique (c : G) (w : FMean A) (hw : w ∈ X c)
      (hw₁ : n*w=w) (hw₂ : w*n=w) : w = s c := by
    have h₁ : w * s c⁻¹ = n := by
      have hm : w * s c⁻¹ ∈ X 1 := by simpa using hmul hw (hs c⁻¹)
      have h := habs _ hm
      rwa [mul_assoc w,hr,← mul_assoc,hw₁] at h
    have h₂ : s c⁻¹ * s c = n := by
      have hm : s c⁻¹ * s c ∈ X 1 := by simpa using hmul (hs c⁻¹) (hs c)
      have h := habs _ hm
      rwa [mul_assoc (s c⁻¹),hr,← mul_assoc,hl] at h
    calc
      w = w * n := hw₂.symm
      _ = s c := by rw [← h₂,← mul_assoc,h₁,hl]
  refine ⟨s,fun a b => unique _ _ (hmul (hs a) (hs b)) ?_ ?_,hs⟩
  · rw [← mul_assoc,hl]
  · rw [mul_assoc,hr]

end Weighted.Words

/-! ## Invariant -/

namespace Weighted.Words

/-- Common invariant points for a commuting family of right translations.
We first impose finitely many invariances, extending a closed,
midpoint-stable set of solutions one translation at a time. Compactness
then removes the finite restriction. -/
private theorem right_invariant {S G : Type} [Semigroup S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [CommGroup G] (u : S) (b : S → S → S)
    (rc : ∀ z : S, Continuous (fun x : S => x * z))
    (affine : ∀ x y z, b x y * z = b (x*z) (y*z))
    (fix : ∀ {C : Set S}, C.Nonempty → IsClosed C →
      (∀ x ∈ C, ∀ y ∈ C, b x y ∈ C) →
      ∀ n : S, (∀ x ∈ C, x*n ∈ C) → ∃ x ∈ C, x*n = x)
    (s : G → S) (hs : ∀ a c, s a * s c = s (a*c)) :
    ∃ x : S, ∀ a, x*s a = x := by
  classical
  let K (a : G) := {x : S | x*s a = x}
  have hc (a : G) : IsClosed (K a) := isClosed_eq (rc _) continuous_id
  have fin (F : Finset G) : (⋂ a ∈ F, K a).Nonempty := by
    induction F using Finset.induction_on with
    | empty => exact ⟨u,Set.mem_iInter₂.mpr (by simp)⟩
    | @insert a F _ ih =>
      let C := ⋂ c ∈ F, K c
      have hC : IsClosed C := isClosed_iInter fun c => isClosed_iInter fun _ => hc c
      have hstable : ∀ x ∈ C, ∀ y ∈ C, b x y ∈ C := by
        intro x hx y hy
        apply Set.mem_iInter₂.mpr
        intro c h
        change b x y * s c = b x y
        rw [affine, show x*s c = x from Set.mem_iInter₂.mp hx c h,
          show y*s c = y from Set.mem_iInter₂.mp hy c h]
      have hmove : ∀ x ∈ C, x*s a ∈ C := by
        intro x hx
        apply Set.mem_iInter₂.mpr
        intro c h
        change x*s a*s c = x*s a
        rw [mul_assoc,hs,mul_comm a c,← hs,← mul_assoc,
          show x*s c = x from Set.mem_iInter₂.mp hx c h]
      obtain ⟨x,hx,he⟩ := fix ih hC hstable (s a) hmove
      refine ⟨x, Set.mem_iInter₂.mpr ?_⟩
      intro c h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact he
      · exact Set.mem_iInter₂.mp hx c h
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty K hc (by
    intro F
    rw [Set.univ_inter]
    exact fin F)
  exact ⟨x, Set.mem_iInter.mp hx⟩

open FMean

/-- An invariant mean supported on the lifted group of means. Each
increment acts by a mean concentrated on its specified fibre. -/
theorem stationary {A G : Type} [Monoid A] [CommGroup G]
    (π : A →* G) (hp : Function.Surjective π) :
    ∃ (m : FMean A) (s : G → FMean A), (∀ a, m * s a = m) ∧
      (∀ a (f g : A → I), (∀ x, π x = a → f x = g x) → s a f = s a g) := by
  obtain ⟨s,hs,hfib⟩ := lift_group π hp
  have affine (x y z : FMean A) : blend x y * z = blend (x*z) (y*z) := by
    apply DFunLike.ext
    intro f
    rfl
  obtain ⟨m,hm⟩ := right_invariant (point (1:A)) blend right_cont affine
    (fun {_} hx hc hmid n ht => fixed_mul hx hc hmid n ht) s hs
  exact ⟨m,s,hm,hfib⟩

end Weighted.Words

/-! ## Simultaneous factorization with common marginals -/

namespace Weighted.Words
open Weighted.Ellis Finset
noncomputable section

abbrev Trace := (ℕ → DU) × (ℕ → DU)

/-- The two lists factor every dilation of the same q. -/
def Aligned (v z : DU) (N : ℕ) (x : DU) (Z : Trace) : Prop :=
  Z.1 N = x ∧ (∀ i ∈ Icc 1 N, Z.1 i * z = Z.1 i) ∧
    (∀ i ∈ Icc 1 N, Suf v z i (Z.2 i)) ∧
    ∃ q : DU, ∀ i ∈ Icc 1 N, dil i q = Z.1 i * Z.2 i

/-- The law of the second list does not depend on the initial word.
For row f the test may use the entire initial segment of the second list
up to and including position f. -/
structure TraceLaw {A : Type} (v z : DU) (N : ℕ) (X : A → DU)
    (m : FMean A) (B : A → FMean Trace) : Prop where
  support : ∀ w (F G : Trace → I), (∀ Z, Aligned v z N (X w) Z → F Z = G Z) →
    B w F = B w G
  marginal : ∀ w w' (F : (ℕ → DU) → I),
    B w (fun Z => F Z.2) = B w' (fun Z => F Z.2)
  row : ∀ f ∈ Icc 1 N, ∀ H : DU → (ℕ → DU) → I,
    (∀ p S T, (∀ i, i ≤ f → S i = T i) → H p S = H p T) →
    m (fun w => B w (fun Z => H (Z.1 f) Z.2)) =
      m (fun w => B w (fun Z => H (X w) Z.2))

private theorem extend_trace {A : Type} [Monoid A] {v z : DU} {i : ℕ}
    {X : A → DU} {m : FMean A} {B : A → FMean Trace}
    (hz : MinId z) (hi : 0 < i) (hX : ∀ w, Generated (X w) ∧ X w * z = X w)
    (hB : TraceLaw v z i X m B) (s : FMean A) (hs : m * s = m)
    (E : A → Prop) (he : ∀ f g : A → I, (∀ y, E y → f y = g y) → s f = s g)
    (hcat : ∀ w y, E y → dil (i+1) (X (w*y)) = dil i (X w) * dil (i+1) (X y)) :
    ∃ B', TraceLaw v z (i+1) X m B' := by
  obtain ⟨T,hT⟩ := extend_suf (v := v) hz i (i+1) hi (by omega)
  let U (y : A) (S : ℕ → DU) (n : ℕ) := if n = i+1 then T (X y) (S i) else S n
  let V (w y : A) (Z : Trace) : Trace :=
    (fun n => if n = i+1 then X w else Z.1 n, U y Z.2)
  let B' (w : A) := s.bind fun y => (B (w*y)).map (V w y)
  have lower (w y : A) (Z : Trace) {n : ℕ} (hn : n ≤ i) :
      (V w y Z).1 n = Z.1 n ∧ (V w y Z).2 n = Z.2 n := by
    simp only [V,U,ite_eq_right (by omega : n ≠ i+1),and_self]
  have aligned (w y : A) (Z : Trace) (hy : E y) (hZ : Aligned v z i (X (w*y)) Z) :
      Aligned v z (i+1) (X w) (V w y Z) := by
    obtain ⟨htop,hp,ht,q,hq⟩ := hZ
    have hii : i ∈ Icc 1 i := mem_Icc.mpr ⟨hi,le_rfl⟩
    obtain ⟨ht',hq'⟩ := hT _ _ (hX y).1 (ht i hii)
    refine ⟨by simp [V],?_,?_,q,?_⟩
    · intro n hn
      rw [mem_Icc] at hn
      by_cases h : n = i+1
      · simpa only [V,h,ite_true] using (hX w).2
      rw [(lower w y Z (show n ≤ i by omega)).1]
      exact hp n (mem_Icc.mpr (by omega))
    · intro n hn
      rw [mem_Icc] at hn
      by_cases h : n = i+1
      · simpa only [V,U,h,ite_true] using ht'
      rw [(lower w y Z (show n ≤ i by omega)).2]
      exact ht n (mem_Icc.mpr (by omega))
    · intro n hn
      rw [mem_Icc] at hn
      by_cases h : n = i+1
      · have eq := hq i hii
        rw [htop] at eq
        simpa only [V,U,h,ite_true] using hq' _ _ q (hcat w y hy) eq (hX w).2
      have hl := lower w y Z (show n ≤ i by omega)
      rw [hl.1,hl.2]
      exact hq n (mem_Icc.mpr (by omega))
  refine ⟨B',?_,?_,?_⟩
  · intro w F G h
    simp only [B',FMean.bind_apply,FMean.map_apply]
    exact he _ _ fun y hy => hB.support _ _ _ fun Z hZ => h _ (aligned w y Z hy hZ)
  · intro w w' F
    simp only [B',FMean.bind_apply,FMean.map_apply]
    exact congrArg s (funext fun y => hB.marginal (w*y) (w'*y) (fun S => F (U y S)))
  · intro f hf H dep
    rw [mem_Icc] at hf
    by_cases h : f = i+1
    · simp only [B',FMean.bind_apply,FMean.map_apply,V,h,ite_true]
    have hfi : f ≤ i := by omega
    have hu (y : A) (p : DU) (S : ℕ → DU) : H p (U y S) = H p S :=
      dep _ _ _ fun n hn => ite_eq_right (by omega : n ≠ i+1)
    let g (w : A) := B w (fun Z => H (Z.1 f) Z.2)
    calc
      _ = (m*s) g := by
        simp only [B',FMean.bind_apply,FMean.map_apply,V,ite_eq_right h,hu,FMean.mul_apply,g]
      _ = m g := by rw [hs]
      _ = m (fun w => B w (fun Z => H (X w) Z.2)) :=
        hB.row f (mem_Icc.mpr ⟨hf.1,hfi⟩) H dep
      _ = _ := by
        apply congrArg m
        funext w
        simp only [B',FMean.bind_apply,FMean.map_apply,V,hu]
        exact (s.const _).symm.trans (congrArg s (funext fun y =>
          hB.marginal w (w*y) (H (X w))))

/-- Append lower rows on the inside of the mean. Suffixes are built in
the reverse order, so no interchange of finitely additive means is needed. -/
theorem traces {v z : DU} (hv : MinId v) (hz : MinId z) (N : ℕ) (hN : 0 < N) :
    ∃ (A : Type) (X : A → DU) (m : FMean A) (B : A → FMean Trace), TraceLaw v z N X m B := by
  obtain ⟨G,inst,π,a,X,hπ,hX,hcat⟩ := word_system hz
  obtain ⟨m,s,hs,hfib⟩ := stationary π hπ
  refine ⟨FreeMonoid G,X,m,?_⟩
  induction N, hN using Nat.le_induction with
  | base =>
    obtain ⟨t,ht⟩ := base_suf hv hz
    let Z (w : FreeMonoid G) : Trace := (fun _ => X w,fun _ => t)
    refine ⟨fun w => FMean.point (Z w),?_,?_,?_⟩
    · intro w F H he
      obtain ⟨q,hq⟩ := dil_surj 1 (by decide) (X w * t)
      refine he (Z w) ⟨rfl,fun _ _ => (hX w).2,?_,q,?_⟩
      · intro i hi
        obtain rfl : i = 1 := by rw [mem_Icc] at hi; omega
        exact ht
      · intro i hi
        obtain rfl : i = 1 := by rw [mem_Icc] at hi; omega
        exact hq
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ _ => rfl
  | succ i hi ih =>
    obtain ⟨B,hB⟩ := ih
    exact extend_trace hz hi hX hB (s _) (hs _) _ (hfib _) (hcat i (i+1) hi (by omega))

end
end Weighted.Words

/-! ## To Law -/

namespace Weighted.Words

open MeasureTheory

/-- On a finite partition, the mean of any union of atoms is the sum of
the means of the individual atoms. This uses only the midpoint identity. -/
private theorem atom_mass {A B : Type} (M : FMean A) (q : A → B) (s : Finset B) :
    ∑ i ∈ s, (M (fun x => bit (q x = i))).val =
      (M (fun x => bit (q x ∈ s))).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FMean.const, bit]
  | @insert a s ha ih =>
    have hid : (fun x => mid (bit (q x = a)) (bit (q x ∈ s))) =
        (fun x => mid (bit (q x ∈ insert a s)) (bit False)) := by
      funext x
      apply Subtype.ext
      by_cases hx : q x = a
      · simp [mid, bit, hx, ha]
      · simp [mid, bit, hx]
    have he := congrArg M hid
    rw [M.preserve, M.preserve, M.const] at he
    have hz : (bit False).val = 0 := by simp [bit]
    have hu := congrArg Subtype.val he
    simp only [mid, hz] at hu
    rw [Finset.sum_insert ha, ih]
    linarith

/-- Replace a mean by a probability measure giving the same values on
all measurable events determined by a fixed finite observation. -/
private theorem finite_law {A B : Type} [MeasurableSpace A] [Finite B]
    (M : FMean A) (r : A → B) :
    ∃ μ : ProbabilityMeasure A, ∀ E : Set A, MeasurableSet E →
      (∀ x y, r x = r y → (x ∈ E ↔ y ∈ E)) →
      (μ : Measure A).real E = (M (fun x => bit (x ∈ E))).val := by
  classical
  let J := ↥(Set.range r)
  let _ : Fintype J := Fintype.ofFinite _
  let q : A → J := Set.rangeFactorization r
  have hq : Function.Surjective q := Set.rangeFactorization_surjective
  let p : J → A := Function.surjInv hq
  have hp (x : A) : r (p (q x)) = r x :=
    congrArg Subtype.val (Function.rightInverse_surjInv hq (q x))
  let w (i : J) := (M (fun x => bit (q x = i))).val
  have hw (i : J) : 0 ≤ w i := (M (fun x => bit (q x = i))).property.1
  let μ : Measure A := ∑ i : J, ENNReal.ofReal (w i) • Measure.dirac (p i)
  have law (E : Set A) (hE : MeasurableSet E)
      (he : ∀ x y, r x = r y → (x ∈ E ↔ y ∈ E)) :
      μ E = ENNReal.ofReal (M (fun x => bit (x ∈ E))).val := by
    let s := Finset.univ.filter (fun i : J => p i ∈ E)
    have eq : (fun x => bit (x ∈ E)) = (fun x => bit (q x ∈ s)) := by
      funext x
      simp [s, he _ _ (hp x)]
    rw [eq, ← atom_mass, ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]
    dsimp only [μ, s]
    rw [sum_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE, Set.indicator_apply]
    by_cases hi : p i ∈ E <;> simp [hi, w]
  have prob : IsProbabilityMeasure μ := by
    constructor
    rw [law Set.univ MeasurableSet.univ (fun _ _ _ => iff_of_true trivial trivial)]
    simp [FMean.const, bit]
  refine ⟨⟨μ,prob⟩, ?_⟩
  intro E hE he
  change μ.real E = _
  rw [measureReal_def, law E hE he, ENNReal.toReal_ofReal]
  exact (M (fun x => bit (x ∈ E))).property.1

/-- Include the truth value of the whole path event among the finite
observations, so its full mass is preserved along with all row laws. -/
theorem toLaw {k : ℕ} (χ : ℕ → Fin k) (N : ℕ) (M : FMean (Labels k))
    (hs : M (fun K => bit (K ∈ square χ N)) = bit True) :
    ∃ μ : ProbabilityMeasure (Labels k), (μ : Measure (Labels k)).real (square χ N) = 1 ∧
      ∀ f ∈ Finset.Icc 1 N, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → ∀ t : ℕ → Fin k,
        (μ : Measure (Labels k)).real {K | ∀ d ∈ S, K f d = t d} =
          (M (fun K => bit (∀ d ∈ S, K f d = t d))).val := by
  classical
  let J := Finset.Icc 1 N
  let r (K : Labels k) : Bool × (↥J → ↥J → Fin k) :=
    (decide (K ∈ square χ N), fun i j => K i j)
  obtain ⟨μ, hμ⟩ := finite_law M r
  refine ⟨μ, ?_, ?_⟩
  · have ht (x y : Labels k) (he : r x = r y) : x ∈ square χ N ↔ y ∈ square χ N := by
      simpa [r] using congrArg Prod.fst he
    rw [hμ _ (square_clopen χ N).isOpen.measurableSet ht, hs]
    simp [bit]
  · intro f hf S hS t
    have hE : IsClopen {K : Labels k | ∀ d ∈ S, K f d = t d} := by
      simp only [Set.ofPred_forall]
      refine isClopen_biInter_finset fun d _ => ?_
      have ht : Continuous (fun K : Labels k => K f d) :=
        (continuous_apply d).comp (continuous_apply f)
      exact (isClopen_discrete {t d}).preimage ht
    apply hμ _ hE.isOpen.measurableSet
    intro x y he
    exact forall_congr' fun d => forall_congr' fun hd => by
      have hd' : x f d = y f d :=
        congrFun (congrFun (congrArg Prod.snd he) ⟨f, hf⟩) ⟨d, hS hd⟩
      rw [hd']

end Weighted.Words

/-! ## The common distribution of auxiliary colourings -/

namespace Weighted.Words
open Weighted.Ellis Filter MeasureTheory Finset

/-- Read the triangular array from the joint law of the factorizations.
For d ≤ f, a cylinder in row f uses no suffix with index larger than f. -/
theorem line_law {k : ℕ} (χ : ℕ → Fin k) : LineLaw χ := by
  obtain ⟨u,hu,hpos⟩ := exists_up
  have color (p : DU) : ∃ c, ∀ᶠ t in (raw p : Filter ℤ), χ t.toNat = c := by
    by_contra hn
    have all : ∀ᶠ t in (raw p : Filter ℤ), ∀ c : Fin k, ¬χ t.toNat = c :=
      eventually_all.mpr fun c => Ultrafilter.eventually_not.mpr fun h => hn ⟨c,h⟩
    obtain ⟨t,ht⟩ := all.exists
    exact ht _ rfl
  choose L hL using color
  intro N hN
  obtain ⟨A,X,m,B,hB⟩ := traces hu hu N hN
  let K (Z : Trace) : Labels k := fun f d => L (Z.1 f * Z.2 d * dil d u)
  let M := m.bind fun w => (B w).map K
  have hs : M (fun W => bit (W ∈ square χ N)) = bit True := by
    simp only [M,FMean.bind_apply,FMean.map_apply]
    refine Eq.trans ?_ (m.const (bit True))
    apply congrArg m
    funext w
    refine Eq.trans ?_ ((B w).const (bit True))
    apply hB.support
    rintro Z ⟨_,hp,ht,q,hq⟩
    have hv := square_of_factor χ (K Z) N hu hu hu hpos Z.1 Z.2 hp ht q hq
      (fun _ _ _ _ => hL _)
    exact congrArg bit (eq_true hv)
  obtain ⟨μ,hμ,he⟩ := toLaw χ N M hs
  refine ⟨μ,hμ,?_⟩
  intro f hf S hS t
  have hN' : N ∈ Icc 1 N := mem_Icc.mpr ⟨hN,le_rfl⟩
  have hsub : S ⊆ Icc 1 N := hS.trans (Icc_subset_Icc_right (mem_Icc.mp hf).2)
  rw [he f hf S hsub t,he N hN' S hsub t]
  let H (p : DU) (U : ℕ → DU) := bit (∀ d ∈ S, L (p * U d * dil d u) = t d)
  have dep : ∀ p U V, (∀ i, i ≤ f → U i = V i) → H p U = H p V := by
    intro p U V h
    apply congrArg bit
    apply propext
    exact forall_congr' fun d => forall_congr' fun hd => by rw [h d (mem_Icc.mp (hS hd)).2]
  have same := (hB.row f hf H dep).trans
    (hB.row N hN' H (fun p U V h => dep p U V fun i hi =>
      h i (hi.trans (mem_Icc.mp hf).2))).symm
  exact congrArg Subtype.val same

end Weighted.Words

namespace Weighted
open MeasureTheory

/-- The common row distribution for every colouring, simultaneously
realizing all finite admissible graphs almost surely. -/
theorem common_array {k : ℕ} (χ : ℕ → Fin k) :
    ∃ μ : ProbabilityMeasure (Labels k), CommonLaw χ (μ : Measure (Labels k)) id :=
  Words.complete χ (Words.line_law χ)

end Weighted

/-! ## Row Law -/

namespace Weighted
open MeasureTheory

/-- The finite cylinder identities of the common law determine identical
probability measures on entire rows indexed by positive columns. -/
theorem CommonLaw.rows {k : ℕ} {χ : ℕ → Fin k} {μ : Measure (Labels k)}
    [IsProbabilityMeasure μ] (h : CommonLaw χ μ id) (f g : ℕ)
    (hf : 0 < f) (hg : 0 < g) :
    μ.map (fun K : Labels k => fun d : ℕ+ => K f d) =
      μ.map (fun K : Labels k => fun d : ℕ+ => K g d) := by
  classical
  let R (e : ℕ) (K : Labels k) (d : ℕ+) := K e d
  have hm (e : ℕ) : Measurable (R e) :=
    measurable_pi_iff.mpr fun d => (measurable_pi_apply d.val).comp (measurable_pi_apply e)
  let P (S : Finset ℕ+) := (μ.map (R f)).map (S.restrict (π := fun _ => Fin k))
  refine IsProjectiveLimit.unique (α := fun _ : ℕ+ => Fin k) (P := P) (fun _ => rfl) ?_
  intro S
  apply Measure.ext_of_singleton
  intro x
  let a (j : S) := j.val.val
  have ha : Function.Injective a := fun _ _ he => Subtype.ext (PNat.coe_injective he)
  let t := Function.extend a x χ
  let D := S.image PNat.val
  have hp : ∀ d ∈ D, 0 < d := by
    intro d hd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
    exact j.pos
  have heq (e : ℕ) :
      ((μ.map (R e)).map (S.restrict (π := fun _ => Fin k))) {x} =
        μ {K | ∀ d ∈ D, K e d = t d} := by
    rw [Measure.map_map S.measurable_restrict (hm e),
      Measure.map_apply (S.measurable_restrict.comp (hm e)) (measurableSet_singleton x)]
    apply congrArg μ
    ext K
    change (fun j : S => K e (a j)) = x ↔ ∀ d ∈ D, K e d = t d
    constructor
    · intro he d hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      exact (congrFun he ⟨j,hj⟩).trans (ha.extend_apply x χ ⟨j,hj⟩).symm
    · intro he
      funext j
      exact (he (a j) (Finset.mem_image.mpr ⟨_, j.property, rfl⟩)).trans (ha.extend_apply x χ j)
  unfold P
  rw [heq, heq, ← ofReal_measureReal (measure_ne_top _ _),
    ← ofReal_measureReal (μ := μ) (s := {K | ∀ d ∈ D, K f d = t d}) (measure_ne_top _ _)]
  exact congrArg ENNReal.ofReal ((h.same g hg D hp t).trans (h.same f hf D hp t).symm)

end Weighted

/-! ## Distribution -/

namespace Weighted
open MeasureTheory

/-- Proposition on the common distribution, with equality of the full
pushforward laws and all graphs inside one probability-one event. -/
theorem array_distribution {k : ℕ} (χ : ℕ → Fin k) :
    ∃ μ : ProbabilityMeasure (Labels k),
      (∀ f g : ℕ, 0 < f → 0 < g →
        (μ : Measure (Labels k)).map (fun K : Labels k => fun d : ℕ+ => K f d) =
        (μ : Measure (Labels k)).map (fun K : Labels k => fun d : ℕ+ => K g d)) ∧
      ∀ᵐ K ∂(μ : Measure (Labels k)), ∀ D E, Admissible D E →
        ∃ h : ℕ → ℕ, StrictMono h ∧ (∀ i, 0 < h i) ∧
          ∀ {d f x i}, Path D E h d f x i → χ x = K f d := by
  obtain ⟨μ,h⟩ := common_array χ
  exact ⟨μ,h.rows,h.paths⟩

end Weighted

/-! ## Ramsey -/

open MeasureTheory Finset

namespace Weighted

/- The finite colour induction needs no numerical Ramsey-number estimate. -/
def triangleBound : ℕ → ℕ
  | 0 => 1
  | n + 1 => triangleBound n * (n + 1) + 1

private lemma triangle_card {k : ℕ} (κ : ℕ → ℕ → Fin k)
    (C : Finset (Fin k)) (s : Finset ℕ)
    (hC : ∀ x ∈ s, ∀ y ∈ s, x < y → κ x y ∈ C)
    (hn : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z →
      ∀ c, κ x y = c → κ y z = c → κ x z = c → False) :
    s.card ≤ triangleBound C.card := by
  induction C using Finset.strongInductionOn generalizing s with
  | _ C ih =>
    by_cases hs : s.Nonempty
    · let x := s.min' hs
      have hx : x ∈ s := s.min'_mem hs
      have hlt : ∀ y ∈ s.erase x, x < y := by
        intro y hy
        exact lt_of_le_of_ne (s.min'_le y (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
      have hsize : (s.erase x).card ≤ triangleBound (C.card - 1) * C.card := by
        apply Finset.card_le_mul_card_image_of_maps_to (f := fun y => κ x y)
        · exact fun y hy => hC x hx y (mem_erase.mp hy).2 (hlt y hy)
        intro c hc
        rw [← card_erase_of_mem hc]
        apply ih _ (erase_ssubset hc)
        · intro y hy z hz hyz
          obtain ⟨hy', hyc⟩ := mem_filter.mp hy
          obtain ⟨hz', hzc⟩ := mem_filter.mp hz
          have hy0 := (mem_erase.mp hy').2
          have hz0 := (mem_erase.mp hz').2
          exact mem_erase.mpr ⟨fun heq => hn x hx y hy0 z hz0
            (hlt y hy') hyz c hyc heq hzc, hC y hy0 z hz0 hyz⟩
        · intro u hu v hv w hw
          exact hn u (mem_erase.mp (mem_filter.mp hu).1).2
            v (mem_erase.mp (mem_filter.mp hv).1).2 w (mem_erase.mp (mem_filter.mp hw).1).2
      rw [card_erase_of_mem hx] at hsize
      cases he : C.card with
      | zero => simp [he] at hsize; simp [triangleBound]; omega
      | succ m => rw [he, Nat.succ_sub_one] at hsize; rw [triangleBound]; omega
    · rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
      exact Nat.zero_le _

theorem exists_triangle {k : ℕ} (κ : ℕ → ℕ → Fin k) (s : Finset ℕ)
    (hs : triangleBound k < s.card) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x < y ∧ y < z ∧
      ∃ c, κ x y = c ∧ κ y z = c ∧ κ x z = c := by
  by_contra! h
  have ht := triangle_card κ univ s (fun _ _ _ _ _ => mem_univ _)
    (fun x hx y hy z hz hxy hyz c ha hb hc => h x hx y hy z hz hxy hyz c ha hb hc)
  simp only [card_univ, Fintype.card_fin] at ht
  omega

/- A factorial supplies a common multiple of all previous differences. -/
private lemma sparse_triangles {k q : ℕ} (hq : 0 < q) (p : ℕ → ℕ → Fin k → ℝ)
    (η : ℝ) (hbad : ∀ M : ℕ, ∃ n : ℕ, 0 < n ∧
      ∀ a u v : ℕ, 0 < a → a ≤ M → 0 < u → u ≤ M → 2*q ∣ u →
        0 < v → v ≤ M → 2*q ∣ v → ∀ c, p a (u*n+v) c < η)
    (N : ℕ) :
    ∃ s : Finset ℕ, s.card = N ∧
      ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z →
        ∃ m : ℕ, 0 < m ∧ 2*q ∣ m ∧ z-y = m*(y-x) ∧ ∀ c, p (y-x) m c < η := by
  induction N with
  | zero => exact ⟨∅, by simp⟩
  | succ N ih =>
    obtain ⟨s, hsize, hs⟩ := ih
    let t := s.sup id
    let D := 2*q*t.factorial
    have hD : 0 < D := Nat.mul_pos (by omega) (Nat.factorial_pos _)
    have hmax : ∀ x ∈ s, x ≤ t := fun _ hx => Finset.le_sup (f := id) hx
    obtain ⟨n, _, hn⟩ := hbad (D+t)
    let w := t+D*n+D
    have htw : t < w := by unfold w; omega
    have hw : w ∉ s := fun h => (not_le.mpr htw) (hmax w h)
    refine ⟨insert w s, by rw [card_insert_of_notMem hw, hsize], ?_⟩
    intro x hx y hy z hz hxy hyz
    have hzw : z ≤ w := by
      rcases mem_insert.mp hz with he | he
      · exact he.le
      · exact le_trans (hmax _ he) htw.le
    have hx' := (mem_insert.mp hx).resolve_left (by omega)
    have hy' := (mem_insert.mp hy).resolve_left (by omega)
    rcases mem_insert.mp hz with rfl | hz'
    · have hyt := hmax y hy'
      have hax : 0 < y-x := by omega
      obtain ⟨r, hr⟩ := Nat.dvd_factorial hax (show y-x ≤ t by omega)
      let u := 2*q*r
      have hu : D = u*(y-x) := by
        unfold D u
        rw [hr]
        ring
      have hup : 0 < u := Nat.pos_of_mul_pos_right (hu ▸ hD : 0 < u*(y-x))
      have hud : 2*q ∣ u := dvd_mul_right _ _
      have hub := Nat.le_mul_of_pos_right u hax
      obtain ⟨b, hbd, hb⟩ : ∃ b, 2*q ∣ b ∧ t-y = b*(y-x) := by
        rcases hyt.eq_or_lt with he | he
        · exact ⟨0, dvd_zero _, by rw [he, Nat.sub_self, zero_mul]⟩
        · have ht : t ∈ s := by
            obtain ⟨i, hi, hi'⟩ := s.exists_mem_eq_sup ⟨x,hx'⟩ id
            change t = i at hi'
            exact hi'.symm ▸ hi
          obtain ⟨b, _, hbd, hb, _⟩ := hs x hx' y hy' t ht hxy he
          exact ⟨b,hbd,hb⟩
      have hbb := Nat.le_mul_of_pos_right b hax
      have hvd := dvd_add hud hbd
      refine ⟨u*n+(u+b), by omega, dvd_add (dvd_mul_of_dvd_left hud n) hvd, ?_,
        hn (y-x) u (u+b) hax (by omega) hup (by omega) hud (by omega) (by omega) hvd⟩
      calc
        _ = (t-y) + D*n + D := by unfold w; omega
        _ = _ := by rw [hb, hu]; ring
    · exact hs x hx' y hy' z hz' hxy hyz

/-- For any row law there is a finite family of affine tests, one of which has
a uniformly positive Schur-event probability at every positive argument. -/
theorem affine_cover (k q : ℕ) (hq : 0 < q) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (κ : Ω → ℕ → Fin k)
    (p : ℕ → ℕ → Fin k → ℝ)
    (hp : ∀ a m c, 0 < a → 0 < m → 2*q ∣ m →
       p a m c = μ.real {ω | κ ω a = c ∧ κ ω (m*a) = c ∧ κ ω ((1+m)*a) = c}) :
    ∃ η : ℝ, 0 < η ∧ ∃ S : Finset (ℕ × ℕ × ℕ × Fin k),
      (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2.1 ∧ 2*q ∣ t.2.1 ∧ 0 < t.2.2.1 ∧ 2*q ∣ t.2.2.1) ∧
      ∀ n : ℕ, 0 < n → ∃ t ∈ S, η ≤ p t.1 (t.2.1*n+t.2.2.1) t.2.2.2 := by
  classical
  let R := triangleBound k + 1
  let H := R*(R*(R*k))
  let η : ℝ := 1 / ((H:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,?_⟩
  by_contra! h
  have hbad : ∀ M : ℕ, ∃ n : ℕ, 0 < n ∧
      ∀ a u v : ℕ, 0 < a → a ≤ M → 0 < u → u ≤ M → 2*q ∣ u →
        0 < v → v ≤ M → 2*q ∣ v → ∀ c, p a (u*n+v) c < η := by
    intro M
    let I := Finset.Icc 1 M
    let J := I.filter (fun u => 2*q ∣ u)
    let S := I ×ˢ J ×ˢ J ×ˢ (univ : Finset (Fin k))
    have hS : ∀ t ∈ S, 0 < t.1 ∧ 0 < t.2.1 ∧ 2*q ∣ t.2.1 ∧
        0 < t.2.2.1 ∧ 2*q ∣ t.2.2.1 := by
      rintro ⟨a,u,v,c⟩ ht
      simp only [S, I, J, mem_product, mem_filter, mem_Icc] at ht
      exact ⟨ht.1.1, ht.2.1.1.1, ht.2.1.2, ht.2.2.1.1.1, ht.2.2.1.2⟩
    obtain ⟨n, hnp, hn⟩ := h S hS
    refine ⟨n,hnp,?_⟩
    intro a u v ha ha' hu hu' hud hv hv' hvd c
    exact hn (a,u,v,c) (by simp [S,J,I,ha',hu',hud,hv',hvd,
      Nat.one_le_iff_ne_zero.mpr ha.ne',Nat.one_le_iff_ne_zero.mpr hu.ne',
      Nat.one_le_iff_ne_zero.mpr hv.ne'])
  obtain ⟨s, hsize, hs⟩ := sparse_triangles hq p η hbad R
  let T := s ×ˢ s ×ˢ s ×ˢ (univ : Finset (Fin k))
  let E : ℕ × ℕ × ℕ × Fin k → Set Ω := fun (x,y,z,c) =>
    {ω | x < y ∧ y < z ∧ κ ω (y-x) = c ∧ κ ω (z-y) = c ∧ κ ω (z-x) = c}
  have hT : T.card = H := by simp [T, H, hsize]
  have hfull : (⋃ t ∈ T, E t) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,c,ha,hb,hc⟩ :=
      exists_triangle (fun i j => κ ω (j-i)) s (by rw [hsize]; exact Nat.lt_succ_self _)
    exact Set.mem_iUnion₂.mpr ⟨(x,y,z,c),by simp [T,hx,hy,hz],hxy,hyz,ha,hb,hc⟩
  have hE : ∀ t ∈ T, μ.real (E t) ≤ η := by
    rintro ⟨x,y,z,c⟩ ht
    simp only [T,mem_product] at ht
    by_cases hxyz : x < y ∧ y < z
    · obtain ⟨hxy,hyz⟩ := hxyz
      obtain ⟨m,hm,hmd,hmy,hp'⟩ := hs x ht.1 y ht.2.1 z ht.2.2.1 hxy hyz
      have he : z-x = (1+m)*(y-x) := by rw [add_mul,one_mul]; omega
      have hmc := hp' c
      rw [hp _ _ c (by omega) hm hmd] at hmc
      simpa [E,hxy,hyz,hmy,he] using hmc.le
    · have hempty : E (x,y,z,c) = ∅ := Set.eq_empty_of_forall_notMem
        (fun _ he => hxyz ⟨he.1,he.2.1⟩)
      rw [hempty,measureReal_empty]
      exact hη.le
  have hprob : (1:ℝ) < 1 := calc
    1 = μ.real (⋃ t ∈ T, E t) := by rw [hfull,probReal_univ]
    _ ≤ ∑ t ∈ T, μ.real (E t) := measureReal_biUnion_finset_le T E
    _ ≤ ∑ _t ∈ T, η := Finset.sum_le_sum hE
    _ = (H:ℝ)*η := by rw [Finset.sum_const,hT,nsmul_eq_mul]
    _ < 1 := by
      rw [show η = 1 / ((H:ℝ)+1) from rfl, ← mul_div_assoc, mul_one]
      exact (div_lt_one (by positivity)).mpr (by linarith)
  exact lt_irrefl _ hprob

end Weighted

/-! ## Pair -/

open MeasureTheory
namespace Weighted

private def pairGraph (a : ℕ) (F : Finset ℕ) : Graph :=
  fun e f => ∃ m ∈ F, (e = a ∨ e = m*a) ∧ f = (1+m)*a

private def pairVertices (a : ℕ) (F : Finset ℕ) : Finset ℕ :=
  insert a (F.image (fun m => m*a) ∪ F.image (fun m => (1+m)*a))

private theorem pair_admissible {a : ℕ} (ha : 0 < a) {F : Finset ℕ}
    (hm : ∀ m ∈ F, 2 ≤ m) : Admissible (pairVertices a F) (pairGraph a F) := by
  constructor
  · intro d hd
    simp only [pairVertices, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hd
    rcases hd with rfl | (⟨m, h, rfl⟩ | ⟨m, h, rfl⟩)
    · exact ha
    · exact Nat.mul_pos (by have := hm m h; omega) ha
    · positivity
  · rintro e f ⟨m, h, (rfl | rfl), rfl⟩
    · have := hm m h
      exact ⟨Finset.mem_insert_self .., Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)),
        by rw [add_mul, one_mul]; exact Nat.lt_add_of_pos_right (by positivity)⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)),
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)),
        by rw [add_mul, one_mul]; omega⟩
  · rintro e f g l ⟨m, h, he, rfl⟩ ⟨n, hn, hg, rfl⟩ eq
    have hh := hm m h
    have ht := hm n hn
    have mn : 1 < m*n := by have := Nat.mul_le_mul hh ht; omega
    rcases he with rfl|rfl <;> rcases hg with rfl|rfl
    · exact ⟨rfl, Nat.eq_of_mul_eq_mul_right ha eq⟩
    · have bad : (1+m)*n = 1+n := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha ha)
        linear_combination eq
      rw [add_mul,one_mul] at bad
      omega
    · have bad : 1+m = (1+n)*m := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha ha)
        linear_combination eq
      rw [add_mul,one_mul,mul_comm n m] at bad
      omega
    · have same : (1+m)*n = (1+n)*m := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha ha)
        linear_combination eq
      rw [add_mul,add_mul,one_mul,one_mul,mul_comm n m] at same
      have : m = n := by omega
      subst n
      exact ⟨rfl,rfl⟩

/-- One graph handles the whole family. The diagonal uses a path of length zero. -/
theorem pairs_of_valid {k : ℕ} {χ : ℕ → Fin k} {K : Labels k} (hv : Valid χ K)
    {a : ℕ} (ha : 0 < a) (F : Finset ℕ) (c : Fin k)
    (ht : ∀ m ∈ F, 2 ≤ m ∧ K ((1+m)*a) a = c ∧ K ((1+m)*a) (m*a) = c ∧ K ((1+m)*a) ((1+m)*a) = c) :
    ∃ B : Set ℕ, InfinitePos B ∧ ∀ m ∈ F, MonoPair χ B m c := by
  have ad := pair_admissible ha (fun m (h : m ∈ F) => (ht m h).1)
  obtain ⟨h, hm, hp, hr⟩ := hv _ _ ad
  refine ⟨_, scale_infinite ha hm hp, ?_⟩
  rintro m hF _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  obtain ⟨_, h1, h2, h3⟩ := ht m hF
  have ea : pairGraph a F a ((1+m)*a) := ⟨m,hF,Or.inl rfl,rfl⟩
  have eb : pairGraph a F (m*a) ((1+m)*a) := ⟨m,hF,Or.inr rfl,rfl⟩
  rcases lt_trichotomy j i with lt|rfl|lt
  · have p := hr (.step (.start (ad.inside ea).1) ea lt)
    rw [show (1+m)*a-a = m*a by rw [add_mul,one_mul]; omega, mul_assoc m a] at p
    exact p.trans h1
  · rw [show a*h j + m*(a*h j) = (1+m)*a*h j by ring]
    exact (hr (.start (ad.inside ea).2.1)).trans h3
  · have p := hr (.step (.start (ad.inside eb).1) eb lt)
    rw [show (1+m)*a-m*a = a by rw [add_mul,one_mul]; omega, mul_assoc m a, add_comm] at p
    exact p.trans h2

end Weighted

/-! ## Density -/

namespace Weighted
open Filter MeasureTheory
open scoped Classical Topology
noncomputable section

/-- The real cardinality of the positive elements of a set through N. -/
def densityCount (S : Set ℕ) (N : ℕ) : ℝ :=
  ((Finset.Icc 1 N).filter (fun m => m ∈ S)).card

private theorem densityCount_le (S : Set ℕ) (N : ℕ) : densityCount S N ≤ N := by
  unfold densityCount
  exact_mod_cast (Finset.card_filter_le (Finset.Icc 1 N) (fun m => m ∈ S)).trans
    (by simp [Nat.card_Icc])

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

private theorem densityCount_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Set ℕ) (hm : ∀ n, MeasurableSet {ω | n ∈ S ω}) (N : ℕ) :
    Integrable (fun ω => densityCount (S ω) N) μ ∧
    (∫ ω, densityCount (S ω) N ∂μ) = ∑ n ∈ Finset.Icc 1 N, μ.real {ω | n ∈ S ω} := by
  let g (n : ℕ) : Ω → ℝ := {ω | n ∈ S ω}.indicator 1
  have hg (n : ℕ) : Integrable (g n) μ :=
    (integrable_const (1 : ℝ)).indicator (hm n)
  have heq (ω : Ω) : densityCount (S ω) N = ∑ n ∈ Finset.Icc 1 N, g n ω := by
    simp only [densityCount, g, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
      Finset.sum_boole]
  simp_rw [heq]
  refine ⟨integrable_finsetSum _ (fun n _ => hg n), ?_⟩
  rw [integral_finsetSum _ (fun n _ => hg n)]
  exact Finset.sum_congr rfl (fun n _ => integral_indicator_one (hm n))

/-- Each affine map is injective, so expected hits along it are bounded by
the expected total count, without any independence hypothesis. -/
private theorem affine_count_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Set ℕ) (hm : ∀ n, MeasurableSet {ω | n ∈ S ω})
    (u v L N : ℕ) (hu : 0 < u) (huv : u + v ≤ L) :
    (∑ n ∈ Finset.Icc 1 (N / L), μ.real {ω | u * n + v ∈ S ω}) ≤
      ∫ ω, densityCount (S ω) N ∂μ := by
  rw [(densityCount_integral μ S hm N).2]
  let f (n : ℕ) := u * n + v
  have hinj : Function.Injective f :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hu (Nat.add_right_cancel he)
  have hsub : (Finset.Icc 1 (N / L)).image f ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hn, hn'⟩ := Finset.mem_Icc.mp hn
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact (show 1 ≤ u * n from Nat.mul_pos hu hn).trans (Nat.le_add_right _ _)
    · calc
        f n ≤ u * n + v * n := Nat.add_le_add_left (Nat.le_mul_of_pos_right v hn) _
        _ = (u + v) * n := (Nat.add_mul _ _ _).symm
        _ ≤ L * (N / L) := Nat.mul_le_mul huv hn'
        _ ≤ N := Nat.mul_div_le _ _
  let p (m : ℕ) := μ.real {ω | m ∈ S ω}
  calc
    _ = ∑ m ∈ (Finset.Icc 1 (N / L)).image f, p m :=
      (Finset.sum_image (f := p) hinj.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => measureReal_nonneg)

/-- A bounded form of reverse Fatou.  If every point eventually fell
below the half-threshold, the integrated excess would tend to zero. -/
private theorem recurrent_sample (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → Ω → ℝ) (hf : ∀ N, Integrable (f N) μ)
    (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) (hb : ∀ N ω, f N ω ≤ C)
    (hav : ∀ᶠ N in atTop, ε ≤ ∫ ω, f N ω ∂μ) :
    (∀ᶠ N in atTop, ∃ ω, ε/2 ≤ f N ω) ∧ (∃ ω, ∃ᶠ N in atTop, ε/2 ≤ f N ω) := by
  constructor
  · filter_upwards [hav] with N hN
    by_contra! h
    have hi := integral_mono (hf N) (integrable_const (ε/2)) (fun ω => (h ω).le)
    simp at hi
    linarith
  · by_contra h
    have hsmall (ω : Ω) : ∀ᶠ N in atTop, f N ω < ε/2 := by
      simpa only [not_le] using not_frequently.mp (fun he => h ⟨ω, he⟩)
    let g (N : ℕ) (ω : Ω) := max (f N ω - ε/2) 0
    have hg (N : ℕ) : Integrable (g N) μ :=
      ((hf N).sub (integrable_const (ε/2))).sup (integrable_const (0 : ℝ))
    have hgb (N : ℕ) : ∀ᵐ ω ∂μ, ‖g N ω‖ ≤ C := by
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g N ω from le_max_right _ _)]
      exact max_le (by linarith [hb N ω]) hC
    have hg0 : Tendsto (fun N => ∫ ω, g N ω ∂μ) atTop (𝓝 0) := by
      have hlim : ∀ᵐ ω ∂μ, Tendsto (fun N => g N ω) atTop (𝓝 (0 : ℝ)) := by
        refine Eventually.of_forall fun ω => tendsto_const_nhds.congr' ?_
        filter_upwards [hsmall ω] with N hN
        exact (max_eq_right (sub_nonpos.mpr hN.le)).symm
      simpa using tendsto_integral_of_dominated_convergence (F := g) (f := fun _ => 0)
        (fun _ => C) (fun N => (hg N).aestronglyMeasurable) (integrable_const C) hgb hlim
    obtain ⟨N, hn, ht⟩ := (hav.and (hg0.eventually_lt_const (show 0 < ε/2 by positivity))).exists
    have hi := integral_mono ((hf N).sub (integrable_const (ε/2))) (hg N)
      (fun ω => le_max_left _ _)
    change (∫ ω, f N ω - ε/2 ∂μ) ≤ ∫ ω, g N ω ∂μ at hi
    rw [integral_sub (hf N) (integrable_const _)] at hi
    simp only [integral_const, probReal_univ, one_smul] at hi
    linarith

/-- An affine cover in probability gives simultaneous positive proportions
at all large scales, and one fixed sample and index of positive upper density. -/
theorem density_of_cover (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : ι → Ω → Set ℕ) (hm : ∀ i n, MeasurableSet {ω | n ∈ M i ω})
    (u v : ι → ℕ) (hu : ∀ i, 0 < u i) (η : ℝ) (hη : 0 < η)
    (hcover : ∀ n : ℕ, 0 < n → ∃ i, η ≤ μ.real {ω | u i * n + v i ∈ M i ω}) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ᶠ N : ℕ in atTop, ∃ i ω, δ * (N : ℝ) ≤ densityCount (M i ω) N) ∧
      ∃ i ω, ∃ᶠ N : ℕ in atTop, δ * (N : ℝ) ≤ densityCount (M i ω) N := by
  obtain ⟨i₀, _⟩ := hcover 1 (by decide)
  let _ : Nonempty ι := ⟨i₀⟩
  let L := Finset.univ.sup (fun i => u i + v i) + 1
  have hL : 0 < L := Nat.succ_pos _
  have huv (i : ι) : u i + v i ≤ L :=
    (Finset.le_sup (f := fun j => u j + v j) (Finset.mem_univ i)).trans (Nat.le_succ _)
  let C : ℝ := Fintype.card ι
  have hC : 0 < C := by unfold C; positivity
  let ε : ℝ := η / (2 * L)
  have hε : 0 < ε := by unfold ε; positivity
  let S (N : ℕ) (ω : Ω) := ∑ i, densityCount (M i ω) N
  let f (N : ℕ) (ω : Ω) := S N ω / (N : ℝ)
  have hS (N : ℕ) : Integrable (S N) μ :=
    integrable_finsetSum _ (fun i _ => (densityCount_integral μ (M i) (hm i) N).1)
  have hf (N : ℕ) : Integrable (f N) μ := (hS N).div_const _
  have hb (N : ℕ) (ω : Ω) : f N ω ≤ C := by
    by_cases hN : N = 0
    · simpa [f, hN] using hC.le
    rw [show f N ω = S N ω / N from rfl, div_le_iff₀ (by positivity)]
    calc
      S N ω ≤ ∑ _i : ι, (N : ℝ) :=
        Finset.sum_le_sum (fun i _ => densityCount_le (M i ω) N)
      _ = C * N := by simp [C]
  have hcount (N : ℕ) : (N / L : ℕ) * η ≤ ∫ ω, S N ω ∂μ := by
    let p (i : ι) (n : ℕ) := μ.real {ω | u i * n + v i ∈ M i ω}
    calc
      _ = ∑ _n ∈ Finset.Icc 1 (N / L), η := by simp [Nat.card_Icc]
      _ ≤ ∑ n ∈ Finset.Icc 1 (N / L), ∑ i, p i n := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        obtain ⟨i, hi⟩ := hcover n (Finset.mem_Icc.mp hn).1
        exact hi.trans (Finset.single_le_sum (f := fun j => p j n)
          (fun _ _ => measureReal_nonneg) (Finset.mem_univ i))
      _ = ∑ i, ∑ n ∈ Finset.Icc 1 (N / L), p i n := Finset.sum_comm
      _ ≤ ∑ i, ∫ ω, densityCount (M i ω) N ∂μ :=
        Finset.sum_le_sum (fun i _ => affine_count_bound μ (M i) (hm i)
          (u i) (v i) L N (hu i) (huv i))
      _ = _ := (integral_finsetSum _ (fun i _ =>
        (densityCount_integral μ (M i) (hm i) N).1)).symm
  have hav : ∀ᶠ N in atTop, ε ≤ ∫ ω, f N ω ∂μ := by
    filter_upwards [eventually_ge_atTop (2 * L)] with N hn
    have hN : 0 < N := lt_of_lt_of_le (by positivity) hn
    have hlarge : N ≤ N / L * (2 * L) := by
      have hlt : N < N / L * L + L := Nat.lt_div_mul_add hL
      rw [← Nat.mul_assoc, Nat.mul_comm (N/L) 2, Nat.mul_assoc]
      omega
    have hlarge' : (N : ℝ) ≤ ((N / L : ℕ) : ℝ) * (2 * L) := by exact_mod_cast hlarge
    unfold f ε
    rw [integral_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      η * (N : ℝ) ≤ η * (((N / L : ℕ) : ℝ) * (2 * L)) := mul_le_mul_of_nonneg_left hlarge' hη.le
      _ = ((N / L : ℕ) : ℝ) * η * (2 * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcount N) (by positivity)
  obtain ⟨h₁, ω₀, h₂⟩ := recurrent_sample μ f hf C ε hC.le hε hb hav
  let δ : ℝ := (ε / 2) / C
  have hex (N : ℕ) (ω : Ω) (h : ε/2 ≤ f N ω) :
      ∃ i, δ * N ≤ densityCount (M i ω) N := by
    have hN : N ≠ 0 := by
      intro hN
      simp [f, hN] at h
      linarith
    have hs : ∑ _i : ι, δ * (N : ℝ) ≤ S N ω := by
      calc
        _ = C * (δ * (N : ℝ)) := by simp [C]
        _ = ε / 2 * (N : ℝ) := by rw [← mul_assoc, mul_div_cancel₀ _ hC.ne']
        _ ≤ _ := (le_div_iff₀ (by positivity : (0 : ℝ) < N)).mp h
    obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty
      (g := fun i => densityCount (M i ω) N) hs
    exact ⟨i, hi⟩
  refine ⟨δ, by unfold δ; positivity, ?_, ?_⟩
  · filter_upwards [h₁] with N hn
    obtain ⟨ω, hω⟩ := hn
    obtain ⟨i, hi⟩ := hex N ω hω
    exact ⟨i, ω, hi⟩
  · obtain ⟨i, hi⟩ := frequently_exists.mp (h₂.mono (fun N => hex N ω₀))
    exact ⟨i, ω₀, hi⟩

end
end Weighted

/-! ## Upper Density -/

namespace Weighted
open Filter

/-- The frequently-large counting formulation gives the paper's actual limsup. -/
theorem positive_limsup {S : Set ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∃ᶠ N : ℕ in atTop, δ * (N : ℝ) ≤ densityCount S N) :
    0 < Filter.limsup (fun N : ℕ => densityCount S N / (N : ℝ)) atTop := by
  refine hδ.trans_le (le_limsup_of_frequently_le ?_ ?_)
  · refine h.mp ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < N)).mpr
  · exact isBoundedUnder_of_eventually_le (a := (1 : ℝ)) (Eventually.of_forall
      (fun N => div_le_one_of_le₀ (densityCount_le S N) (Nat.cast_nonneg N)))

end Weighted

/-! ## Main Density -/

namespace Weighted

open Filter MeasureTheory
open scoped Classical

/-- The three conclusions in Theorem 1. Part (ii) quantifies over finite
subsets including the empty set, and part (iii) uses positive slopes and offsets. -/
def DensityConclusions {k : ℕ} (χ : ℕ → Fin k) (q : ℕ) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∃ (B : Set ℕ) (c : Fin k),
    InfinitePos B ∧ δ * N ≤ densityCount {m | 2*q ∣ m ∧ MonoPair χ B m c} N) ∧
  (∃ (c : Fin k) (M : Set ℕ), (∀ m ∈ M, 0 < m ∧ 2*q ∣ m) ∧
    0 < limsup (fun N : ℕ => densityCount M N / (N : ℝ)) atTop ∧
    ∀ F : Finset ℕ, (∀ m ∈ F, m ∈ M) →
      ∃ B : Set ℕ, InfinitePos B ∧ ∀ m ∈ F, MonoPair χ B m c) ∧
  (∃ A : Finset (ℕ × ℕ),
    (∀ t ∈ A, 0 < t.1 ∧ 2*q ∣ t.1 ∧ 0 < t.2 ∧ 2*q ∣ t.2) ∧
    ∀ n : ℕ, 0 < n → ∃ t ∈ A, Good χ (t.1 * n + t.2))

private theorem restrict_count {k : ℕ} (χ : ℕ → Fin k) (q N : ℕ) (M : Set ℕ) (c : Fin k)
    (hd : ∀ m ∈ M, 2*q ∣ m)
    (hw : ∀ F : Finset ℕ, (∀ m ∈ F, m ∈ M) →
      ∃ B : Set ℕ, InfinitePos B ∧ ∀ m ∈ F, MonoPair χ B m c) :
    ∃ B : Set ℕ, InfinitePos B ∧ densityCount M N ≤
      densityCount {m | 2*q ∣ m ∧ MonoPair χ B m c} N := by
  let F := (Finset.Icc 1 N).filter (fun m => m ∈ M)
  obtain ⟨B, hB, hs⟩ := hw F (fun _ hm => (Finset.mem_filter.mp hm).2)
  refine ⟨B, hB, ?_⟩
  suffices ∀ T : Set ℕ, (∀ m ∈ F, m ∈ T) → densityCount M N ≤ densityCount T N by
    exact this _ (fun m hm => ⟨hd _ (Finset.mem_filter.mp hm).2, hs _ hm⟩)
  intro T hT
  unfold densityCount
  apply Nat.cast_le.mpr
  exact Finset.card_le_card fun m hm =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, hT m hm⟩

/-- Deduction of all three multiplier conclusions from the common array law. -/
theorem density_of_commonLaw {k : ℕ} {χ : ℕ → Fin k}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Ω → Labels k} (hl : CommonLaw χ μ K) {q : ℕ} (hq : 0 < q) :
    DensityConclusions χ q := by
  obtain ⟨bad, hbad, hmeas, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hl.paths)
  let T (a m : ℕ) (c : Fin k) : Set Ω := {ω | ω ∉ bad ∧ 2 ≤ m ∧ 2*q ∣ m ∧
    K ω ((1+m)*a) a = c ∧ K ω ((1+m)*a) (m*a) = c ∧ K ω ((1+m)*a) ((1+m)*a) = c}
  have hT (a m : ℕ) (c : Fin k) : MeasurableSet (T a m c) :=
    hmeas.compl.inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((hl.measurable _ _ _).inter ((hl.measurable _ _ _).inter (hl.measurable _ _ _)))))
  let p (a m : ℕ) (c : Fin k) := μ.real (T a m c)
  have hp (a m : ℕ) (c : Fin k) (ha : 0 < a) (hm : 0 < m) (hd : 2*q ∣ m) :
      p a m c = μ.real {ω | K ω 1 a = c ∧ K ω 1 (m*a) = c ∧ K ω 1 ((1+m)*a) = c} := by
    have hm' : 2 ≤ m := le_trans (by omega) (Nat.le_of_dvd hm hd)
    have hs : ∀ d ∈ ({a,m*a,(1+m)*a} : Finset ℕ), 0 < d := by
      simp [ha, Nat.mul_pos hm ha, Nat.mul_pos (by omega : 0 < 1+m) ha]
    have hrow := hl.same ((1+m)*a) (by positivity) _ hs (fun _ => c)
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at hrow
    refine Eq.trans ?_ hrow
    apply measureReal_congr
    have hok : ∀ᵐ ω ∂μ, ω ∉ bad := by simpa [ae_iff] using hnull
    filter_upwards [hok] with ω hw
    exact ⟨fun h => h.2.2.2, fun h => ⟨hw, hm', hd, h⟩⟩
  obtain ⟨η, hη, S, hS, hc⟩ := affine_cover k q hq μ (fun ω => K ω 1) p hp
  let M (i : ↥S) (ω : Ω) : Set ℕ := {m | ω ∈ T i.val.1 m i.val.2.2.2}
  let u (i : ↥S) := i.val.2.1
  let v (i : ↥S) := i.val.2.2.1
  have hcover : ∀ n : ℕ, 0 < n → ∃ i : ↥S, η ≤ μ.real {ω | u i * n + v i ∈ M i ω} := by
    intro n hn
    obtain ⟨t, ht, ht'⟩ := hc n hn
    exact ⟨⟨t, ht⟩, ht'⟩
  obtain ⟨δ, hδ, h₁, h₂⟩ := density_of_cover μ M (fun _ _ => hT _ _ _) u v
    (fun i => (hS _ i.property).2.1) η hη hcover
  have liftF (i : ↥S) (ω : Ω) (F : Finset ℕ) (hF : ∀ m ∈ F, m ∈ M i ω) :
      ∃ B : Set ℕ, InfinitePos B ∧ ∀ m ∈ F, MonoPair χ B m i.val.2.2.2 := by
    by_cases hw : ω ∈ bad
    · obtain ⟨ω', hv⟩ := hl.paths.exists
      exact pairs_of_valid hv (hS _ i.property).1 F _ (fun m hm => False.elim ((hF m hm).1 hw))
    have hv : Valid χ (K ω) := by_contra fun hn => hw (hbad hn)
    exact pairs_of_valid hv (hS _ i.property).1 F _ (fun m hm =>
      ⟨(hF m hm).2.1, (hF m hm).2.2.2⟩)
  refine ⟨⟨δ, hδ, ?_⟩, ?_, ?_⟩
  · filter_upwards [h₁] with N hn
    obtain ⟨i, ω, hω⟩ := hn
    obtain ⟨B, hB, hs⟩ := restrict_count χ q N (M i ω) i.val.2.2.2
      (fun _ hm => hm.2.2.1) (liftF i ω)
    exact ⟨B, i.val.2.2.2, hB, hω.trans hs⟩
  · obtain ⟨i, ω, hi⟩ := h₂
    exact ⟨i.val.2.2.2, M i ω, fun _ hm => ⟨lt_of_lt_of_le (by decide : 0 < 2) hm.2.1,
      hm.2.2.1⟩, positive_limsup hδ hi, liftF i ω⟩
  · refine ⟨S.image (fun t => (t.2.1, t.2.2.1)), ?_, ?_⟩
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      exact (hS s hs).2
    · intro n hn
      obtain ⟨i, hi⟩ := hcover n hn
      let m := u i * n + v i
      obtain ⟨ω, hω⟩ : ∃ ω, m ∈ M i ω := by
        by_contra! hem
        have hzero : {ω | m ∈ M i ω} = ∅ := Set.eq_empty_iff_forall_notMem.mpr hem
        change η ≤ μ.real {ω | m ∈ M i ω} at hi
        rw [hzero, measureReal_empty] at hi
        exact (not_le.mpr hη) hi
      obtain ⟨B, hB, hs⟩ := liftF i ω {m} (by simpa using hω)
      exact ⟨(u i, v i), Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩, B, i.val.2.2.2,
        hB, hs m (Finset.mem_singleton_self _)⟩

end Weighted

open Filter
open scoped Classical
namespace BLMS

/-- Theorem 1.1. For each sufficiently large N the same B and colour
work for all the counted multipliers, including x = y and both orders. -/
theorem theorem_1_1 {k : ℕ} (χ : ℕ → Fin k) (q : ℕ) (hq : 0 < q) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
      ∃ (B : Set ℕ) (i : Fin k), B.Infinite ∧ (∀ x ∈ B, 0 < x) ∧
      η * (N : ℝ) ≤ (((Finset.Icc 1 N).filter fun m =>
        2*q ∣ m ∧ ∀ x ∈ B, ∀ y ∈ B, χ (x + m*y) = i).card : ℝ) := by
  obtain ⟨η,hη,h⟩ := (Weighted.density_of_commonLaw
    (Classical.choose_spec (Weighted.common_array χ)) hq).1
  refine ⟨η, hη, ?_⟩
  filter_upwards [h] with N hN
  obtain ⟨B,i,hB,hm⟩ := hN
  refine ⟨B,i,hB.1,hB.2,?_⟩
  have aux (S : Set ℕ) (P : ℕ → Prop) [DecidablePred P] (hp : ∀ m, m ∈ S ↔ P m) :
      Weighted.densityCount S N = (((Finset.Icc 1 N).filter P).card : ℝ) := by
    unfold Weighted.densityCount
    apply congrArg Nat.cast
    apply congrArg Finset.card
    ext m
    simp only [Finset.mem_filter, hp m]
  exact hm.trans_eq (aux _ _ (fun _ => Iff.rfl))

end BLMS
