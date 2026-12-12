import RowElimination

/-!
# Uniform degree for the exceptional locus of membership in a span of functions
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {x y : P} {d n : ℕ}

def readFn (f : B → Curve) (p : P) : B → ℝ := fun b => value (f b) p

def testAt (s : Finset I) (f : I → B → Curve) (g : B → Curve) (p : P) :=
  belongs s (fun i => readFn (f i) p) (readFn g p)

def cutPoly (a : B → Curve) (b : B) (g : B → Curve) (j : B) :=
  a b * g j - g b * a j

def loss : ℕ → ℕ → ℕ
  | 0,d => d
  | n+1,d => d + loss n (d+d)

lemma loss_le (n d : ℕ) : d ≤ loss n d := by
  cases n with
  | zero => exact le_rfl
  | succ k => rw [loss];omega

lemma read_cut (a : B → Curve) (b : B) (g : B → Curve) (p : P) :
    readFn (cutPoly a b g) p = cut (readFn a p) b (readFn g p) := by
  ext
  simp [readFn,cutPoly,value,cut]

lemma cut_degree {a g : B → Curve} (b : B)
    (h : ∀ t, (a t).totalDegree ≤ d) (l : ∀ t, (g t).totalDegree ≤ d) (j : B) :
    (cutPoly a b g j).totalDegree ≤ d+d :=
  (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add (h b) (l j)))
    ((totalDegree_mul ..).trans (Nat.add_le_add (l b) (h j))))

lemma vacant {f : I → B → Curve} {g : B → Curve}
    (z : ∀ i ∈ s, ∀ b, f i b = 0) (deg : ∀ b, (g b).totalDegree ≤ d) :
    ∃ H : Curve, H ≠ 0 ∧ H.totalDegree ≤ d ∧
      ∀ p q, value H p ≠ 0 → value H q ≠ 0 → (testAt s f g p ↔ testAt s f g q) := by
  by_cases e : ∀ b, g b = 0
  · have t (p : P) : testAt s f g p := by
      have h : readFn g p = 0 := by ext; simp [readFn,e,value]
      unfold testAt
      rw [h]
      exact Submodule.zero_mem _
    exact ⟨1,one_ne_zero,by simp,fun p q _ _ => iff_of_true (t p) (t q)⟩
  push Not at e
  obtain ⟨b,nb⟩ := e
  have no (p : P) (np : value (g b) p ≠ 0) (t : testAt s f g p) : False :=
    np (belongs.at_zero t b (fun i hi => by simp [readFn,z i hi,value]))
  exact ⟨g b,nb,deg _,fun p q u v => iff_of_false (no p u) (no q v)⟩

theorem rank_locus (n : ℕ) (size : s.card ≤ n) (f : I → B → Curve) (g : B → Curve)
    (deg : ∀ i ∈ s, ∀ b, (f i b).totalDegree ≤ d) (dg : ∀ b, (g b).totalDegree ≤ d) :
    ∃ H : Curve, H ≠ 0 ∧ H.totalDegree ≤ loss n d ∧
      ∀ p q, value H p ≠ 0 → value H q ≠ 0 → (testAt s f g p ↔ testAt s f g q) := by
  induction n generalizing s f g d with
  | zero =>
    rw [loss]
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero size)]
    exact vacant (by simp) dg
  | succ n ih =>
    by_cases z : ∀ i ∈ s, ∀ b, f i b = 0
    · obtain ⟨H,h,r,t⟩ := vacant z dg
      exact ⟨H,h,r.trans (loss_le ..),t⟩
    push Not at z
    obtain ⟨i,hi,b,nz⟩ := z
    have es : (s.erase i).card ≤ n := by rw [card_erase_of_mem hi];omega
    obtain ⟨H,h,r,t⟩ := ih es (d := d+d) (fun j => cutPoly (f i) b (f j)) (cutPoly (f i) b g)
      (fun j hj => cut_degree b (deg i hi) (deg j (mem_erase.mp hj).2))
      (cut_degree b (deg i hi) dg)
    refine ⟨f i b * H,mul_ne_zero nz h,?_,?_⟩
    · rw [loss]
      exact (totalDegree_mul ..).trans (Nat.add_le_add (deg i hi b) r)
    intro p q np nq
    simp only [value,map_mul,mul_ne_zero_iff] at np nq
    have e := t p q np.2 nq.2
    unfold testAt at e ⊢
    simp only [read_cut] at e
    rwa [row_cut _ _ b hi np.1,row_cut _ (readFn g q) b hi nq.1]

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.rank_locus
