import PivotTransfer

/-!
# One polynomial selected from a pivot set captures every mark on almost all lines meeting it
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)
open History (Trio)

variable {S B : Finset ℝ²} {T U : Finset Sweep.Line} {x y z : Sweep.Line → ℝ²}
  {L : Sweep.Line} {m C M r : ℕ} {D : Finset (Rule (Fin r))}
variable {Y : Finset ℝ²} {a : Fin r → ℝ}

lemma covers_source (d : TestList D M) (bn : B.card ≤ M) (ys : Y ⊆ B)
    (fix : Fixes B Y a) : ∀ q ∈ Y, value (curve D a) (chart q) = 0 := by
  intro q hq
  let i : B := ⟨q,ys hq⟩
  refine d.covers (x := points B) (i := i) (by rwa [Fintype.card_coe]) ?_
  intro b
  obtain ⟨u,p,g,e⟩ := b (1,0)
  have h := congrArg Prod.fst ((fix u p g i hq).symm.trans e)
  exact zero_ne_one (α := ℝ) h

theorem on_pivots (K : ℕ) (kp : 0 < K) :
    ∃ N : ℕ, ∀ {B Y : Finset ℝ²} {U : Finset Sweep.Line}
      {M r : ℕ} {D : Finset (Rule (Fin r))} {a : Fin r → ℝ},
      N ≤ B.card → NonCollinearFor 5 (B : Set ℝ²) → (∀ l ∈ U, l ∈ four B) →
      Y ⊆ B → TestList D M → B.card ≤ M → Fixes B Y a →
      K*(U.filter (Outside B Y (curve D a))).card < B.card^2 := by
  obtain ⟨N,few⟩ := Fixed.few_mobile K kp
  refine ⟨N,?_⟩
  intro B Y U M r D a big cap sub ys d bn fix
  let V := U.filter (Outside B Y (curve D a))
  have vs : V ⊆ U := filter_subset ..
  obtain ⟨x,y,z,o,q,t⟩ := make_trio (U := V) (fun _ h => sub _ (vs h))
    (fun _ h => (mem_filter.mp h).2) ys (covers_source d bn ys fix)
  exact few big cap o (fun l hl => mobile_if_off d bn o q fix l hl (t l hl))

lemma min_sample (core : Core S T C m L B U) :
    m ≤ C*B.card := by
  have small := pair_bound (S := B) (A := U) (fun l h => (core.all l h).1)
  have a : U.card ≤ B.card^2 :=
    (show U.card ≤ 12*U.card by omega).trans
      (small.trans ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (sq _).symm))
  have b : m^2 ≤ (C*B.card)^2 := by
    rw [mul_pow]
    exact core.dense.trans (Nat.mul_le_mul (Nat.le_self_pow (by decide) _) a)
  by_contra! e
  exact b.not_gt (Nat.pow_lt_pow_left e (by decide))

theorem core_cover (C K : ℕ) (cp : 0 < C) (kp : 0 < K) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ {S B Y : Finset ℝ²} {U T : Finset Sweep.Line} {L : Sweep.Line}
        {D : Finset (Rule (Fin (624*C)))},
      Core S T C m L B U → NonCollinearFor 5 (S : Set ℝ²) →
      Y ⊆ B → Y.Nonempty → TestList D (13*m) →
      ∃ a : Fin (624*C) → ℝ, From Y a ∧ (∀ q ∈ Y, value (curve D a) (chart q) = 0) ∧
        K*(U.filter (Outside B Y (curve D a))).card < m^2 := by
  obtain ⟨N,h⟩ := on_pivots (13^2*K) (by positivity)
  refine ⟨max (2*C) (C*N),?_⟩
  intro m big S B Y U T L D core cap ys ne d
  obtain ⟨cm,n⟩ := max_le_iff.mp big
  have bn : N ≤ B.card := Nat.le_of_mul_le_mul_left (n.trans (min_sample core)) cp
  obtain ⟨a,p,f⟩ := core_basis core cm (by omega) ys ne
  refine ⟨a,p,covers_source d core.size ys f,?_⟩
  have q := (h bn (cap.subset core.sample) (U := U) (fun l hl => (core.all l hl).1)
    ys d core.size f).trans_le (Nat.pow_le_pow_left core.size 2)
  rw [mul_pow,mul_assoc] at q
  exact Nat.lt_of_mul_lt_mul_left q

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.on_pivots
#print axioms OrchardRoots.Freeze.core_cover
