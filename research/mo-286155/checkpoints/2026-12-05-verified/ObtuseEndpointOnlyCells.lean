import ObtusePrefixSlopeCells

namespace OMA.S_mo_286155.ObtuseEndpointOnlyCells

open MirrorTipConventions MirrorEndpointEvents MirrorWordUnfold
open MirrorSlopeSigns MirrorSlopePaths MirrorSlopeCells ObtusePrefixSlopeCells

private noncomputable def tipForm (o p : Point) : Affine :=
  ⟨p.2-o.2,o.1-p.1⟩

private theorem left_formula (o : Point) (m : Mirror) (x : ℝ) :
    (tipForm o m.startPoint).eval x=left o m x := by
  dsimp [tipForm,Affine.eval,left]
  ring

private theorem right_formula (o : Point) (m : Mirror) (x : ℝ) :
    (tipForm o m.endPoint).eval x=right o m x := by
  dsimp [tipForm,Affine.eval,right]
  ring

/-- In one unfolded scene, use only the cuts made by lines from
the source to mirror endpoints. A constant sign makes no cut. -/
noncomputable def sceneTipCuts {n : ℕ} (o : Point) (M : Fin n → Mirror) : List ℝ :=
  (List.finRange n).flatMap fun j =>
    (tipForm o (M j).startPoint).cuts ++ (tipForm o (M j).endPoint).cuts

private theorem negative_gap_iff {a b : ℝ} (straddle : a*b≤0) :
    b-a<0 ↔ (0≤a ∧ b≤0) ∧ (0<a ∨ b<0) := by
  constructor
  · intro negative
    have aNonnegative : 0≤a := by
      by_contra! aNeg
      have bNeg : b<0 := by linarith only [negative,aNeg]
      exact straddle.not_gt (mul_pos_of_neg_of_neg aNeg bNeg)
    have bNonpositive : b≤0 := by
      by_contra! bPos
      have aPos : 0<a := by linarith only [negative,bPos]
      exact straddle.not_gt (mul_pos aPos bPos)
    refine ⟨⟨aNonnegative,bNonpositive⟩,?_⟩
    by_contra! both
    linarith only [negative,both.1,both.2]
  · rintro ⟨⟨aNonnegative,bNonpositive⟩,aPos | bNeg⟩
    · linarith only [aPos,bNonpositive]
    · linarith only [aNonnegative,bNeg]

private theorem gap_sign_of_tip_signs {a b A B : ℝ}
    (first : SameSign a A) (last : SameSign b B) (side : a*b≤0) :
    SameSign (b-a) (B-A) := by
  have after : A*B≤0 := le_of_not_gt (fun pos => side.not_gt ((sign_mul first last).2.mpr pos))
  have sideSwap : b*a≤0 := by rwa [mul_comm]
  have afterSwap : B*A≤0 := by rwa [mul_comm]
  have nonnegA : 0≤a ↔ 0≤A := by simpa only [not_lt] using not_congr first.1
  have nonposB : b≤0 ↔ B≤0 := by simpa only [not_lt] using not_congr last.2
  have nonnegB : 0≤b ↔ 0≤B := by simpa only [not_lt] using not_congr last.1
  have nonposA : a≤0 ↔ A≤0 := by simpa only [not_lt] using not_congr first.2
  constructor
  · rw [negative_gap_iff side,negative_gap_iff after,nonnegA,nonposB,first.2,last.1]
  · have flipped (a b : ℝ) : 0<b-a ↔ a-b<0 := by
      constructor <;> intro sign <;> linarith only [sign]
    rw [flipped,flipped,negative_gap_iff sideSwap,negative_gap_iff afterSwap,nonnegB,nonposA,last.2,first.1]

private theorem contact_of_tip_signs {o : Point} {m : Mirror} {u v : ℝ}
    (first : SameSign (left o m u) (left o m v)) (last : SameSign (right o m u) (right o m v)) :
    ClosedContact ⟨o,(1,u)⟩ m (time o m u) ↔ ClosedContact ⟨o,(1,v)⟩ m (time o m v) := by
  have forward (x y : ℝ) (first : SameSign (left o m x) (left o m y))
      (last : SameSign (right o m x) (right o m y))
      (hit : ClosedContact ⟨o,(1,x)⟩ m (time o m x)) :
      ClosedContact ⟨o,(1,y)⟩ m (time o m y) := by
    obtain ⟨nz,_,positive,straddle⟩ := closed_chart_test.mp hit
    have gap : SameSign (denominator o m x) (denominator o m y) :=
      gap_sign_of_tip_signs first last straddle
    have sameTime : 0<time o m x ↔ 0<time o m y := by
      simp only [time,div_pos_iff,gap.1,gap.2]
    exact closed_chart_test.mpr ⟨(nz_sign gap).mp nz,rfl,sameTime.mp positive,
      le_of_not_gt (fun pos => straddle.not_gt ((sign_mul first last).2.mpr pos))⟩
  exact ⟨forward u v first last,forward v u ⟨first.1.symm,first.2.symm⟩ ⟨last.1.symm,last.2.symm⟩⟩

private noncomputable def comparisonForm (o : Point) (a b : Mirror) : Affine :=
  ⟨comparison o a b 0,comparison o a b 1-comparison o a b 0⟩

private theorem comparison_formula (o : Point) (a b : Mirror) (x : ℝ) :
    (comparisonForm o a b).eval x=comparison o a b x := by
  dsimp [comparisonForm,Affine.eval,comparison,denominator,left,right]
  ring

private theorem root_is_zero {form : Affine} {x : ℝ} (mem : x∈form.cuts) :
    form.eval x=0 := by
  by_cases zero : form.rate=0
  · simp [Affine.cuts,zero] at mem
  · have root : x= -form.offset/form.rate := by simpa [Affine.cuts,zero] using mem
    rw [root,Affine.eval,mul_comm form.rate,div_mul_cancel₀ _ zero,add_neg_cancel]

private theorem time_sub {o : Point} {a b : Mirror} {x : ℝ}
    (first : denominator o a x≠0) (last : denominator o b x≠0) :
    time o a x-time o b x=comparison o a b x/(denominator o a x*denominator o b x) := by
  unfold time comparison
  rw [div_sub_div _ _ first last,mul_comm (denominator o a x) (numerator o b)]

/-- Two disjoint segments that remain reachable on an interval
keep the same order of contact throughout it. -/
theorem contact_order_constant {n : ℕ} (o : Point) (M : Fin n → Mirror)
    (disjoint : ∀ i j, i≠j → Disjoint (M i).closedSegment (M j).closedSegment)
    {i j : Fin n} {u v : ℝ} (range : u≤v)
    (live : ∀ x, u≤x → x≤v →
      ClosedContact ⟨o,(1,x)⟩ (M i) (time o (M i) x) ∧
      ClosedContact ⟨o,(1,x)⟩ (M j) (time o (M j) x)) :
    (time o (M i) u<time o (M j) u) ↔ (time o (M i) v<time o (M j) v) := by
  by_cases equal : i=j
  · simp [equal]
  obtain ⟨hitI,hitJ⟩ := live u le_rfl range
  obtain ⟨hitIV,hitJV⟩ := live v range le_rfl
  have denom (m : Mirror)
      (atU : ClosedContact ⟨o,(1,u)⟩ m (time o m u))
      (atV : ClosedContact ⟨o,(1,v)⟩ m (time o m v)) :
      SameSign (denominator o m u) (denominator o m v) := by
    have positiveU := atU.1
    have positiveV := atV.1
    change 0<time o m u at positiveU
    change 0<time o m v at positiveV
    rw [time,div_pos_iff] at positiveU positiveV
    rcases positiveU with ⟨nu,du⟩ | ⟨nu,du⟩ <;> rcases positiveV with ⟨nv,dv⟩ | ⟨nv,dv⟩
    · exact ⟨by simp [not_lt_of_ge du.le,not_lt_of_ge dv.le],by simp [du,dv]⟩
    · exact (nu.not_gt nv).elim
    · exact (nu.not_gt nv).elim
    · exact ⟨by simp [du,dv],by simp [not_lt_of_ge du.le,not_lt_of_ge dv.le]⟩
  have iSign := denom (M i) hitI hitIV
  have jSign := denom (M j) hitJ hitJV
  have iNonzero := (closed_chart_test.mp hitI).1
  have jNonzero := (closed_chart_test.mp hitJ).1
  have compare : SameSign (comparison o (M i) (M j) u) (comparison o (M i) (M j) v) := by
    rw [←comparison_formula,←comparison_formula]
    apply sign_between _ _ _ _ range
    intro x mem
    by_contra! inside
    obtain ⟨atI,atJ⟩ := live x inside.1 inside.2
    have zero := root_is_zero mem
    rw [comparison_formula] at zero
    have diff := time_sub (closed_chart_test.mp atI).1 (closed_chart_test.mp atJ).1
    rw [zero,zero_div] at diff
    have eq := sub_eq_zero.mp diff
    have member := atJ.2.1
    rw [←eq] at member
    exact Set.disjoint_left.mp (disjoint i j equal) atI.2.1 member
  have products := sign_mul iSign jSign
  calc
    _ ↔ comparison o (M i) (M j) u/(denominator o (M i) u*denominator o (M j) u)<0 := by
      rw [←time_sub iNonzero jNonzero,sub_neg]
    _ ↔ comparison o (M i) (M j) v/(denominator o (M i) v*denominator o (M j) v)<0 := by
      simp only [div_neg_iff,products.1,products.2,compare.1,compare.2]
    _ ↔ _ := by rw [←time_sub ((nz_sign iSign).mp iNonzero) ((nz_sign jSign).mp jNonzero),sub_neg]

/-- On a cell with no endpoint cuts, the unfolded contacts present
and their order are determined by one sample slope. Pairwise
disjointness prevents two valid contacts from exchanging order. -/
theorem disjoint_scene_contacts_of_no_tip_cut {n : ℕ} (o : Point) (M : Fin n → Mirror)
    (disjoint : ∀ i j, i≠j → Disjoint (M i).closedSegment (M j).closedSegment)
    {u v : ℝ} (order : u≤v)
    (empty : ∀ x∈sceneTipCuts o M, x<u ∨ v<x) :
    SameContacts o M u v := by
  have signs (j : Fin n) (x : ℝ) (ux : u≤x) (xv : x≤v) :
      SameSign (left o (M j) u) (left o (M j) x) ∧ SameSign (right o (M j) u) (right o (M j) x) := by
    have cut (s : ℝ) (mem : s∈((tipForm o (M j).startPoint).cuts ++ (tipForm o (M j).endPoint).cuts)) :
        s<u ∨ x<s := (empty s (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,mem⟩)).imp id (xv.trans_lt ·)
    have L := sign_between (tipForm o (M j).startPoint) u x
      (fun s mem => cut s (List.mem_append_left _ mem)) ux
    have R := sign_between (tipForm o (M j).endPoint) u x
      (fun s mem => cut s (List.mem_append_right _ mem)) ux
    exact ⟨by simpa only [left_formula] using L,by simpa only [right_formula] using R⟩
  have present (j : Fin n) (x : ℝ) (ux : u≤x) (xv : x≤v) :=
    contact_of_tip_signs (signs j x ux xv).1 (signs j x ux xv).2
  refine ⟨fun j => present j v order le_rfl,fun i j hitI hitJ => ?_⟩
  exact contact_order_constant o M disjoint order (fun x ux xv =>
    ⟨(present i x ux xv).mp hitI,(present j x ux xv).mp hitJ⟩)

/-- Each possible next mirror contributes at most two cuts. -/
theorem scene_tip_cuts_length {n : ℕ} (o : Point) (M : Fin n → Mirror) :
    (sceneTipCuts o M).length≤2*n := by
  have atMostOne (f : Affine) : f.cuts.length≤1 := by
    unfold Affine.cuts
    split <;> simp
  have count (indices : List (Fin n)) :
      (indices.flatMap (fun j => (tipForm o (M j).startPoint).cuts ++
        (tipForm o (M j).endPoint).cuts)).length≤2*indices.length := by
    induction indices with
    | nil => simp
    | cons j rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have l := atMostOne (tipForm o (M j).startPoint)
      have r := atMostOne (tipForm o (M j).endPoint)
      omega
  simpa only [sceneTipCuts,List.length_finRange] using count (List.finRange n)

/-- Between the tip cuts of the current prefix, one sample describes
the next contacts of all slopes in the same open cell. -/
theorem same_contacts_on_tip_cell {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {lo hi u v : ℝ}
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (left : u∈Set.Ioo lo hi) (right : v∈Set.Ioo lo hi)
    (empty : ∀ x∈sceneTipCuts o (copy ms word), x≤lo ∨ hi≤x) :
    SameContacts o (copy ms word) u v := by
  have unfolded (i j : Fin n) (ne : i≠j) :
      Disjoint (copy ms word i).closedSegment (copy ms word j).closedSegment :=
    (MirrorFrame.map_disjoint (frame (word.map ms)) (ms i) (ms j)).mpr (disjoint i j ne)
  rcases le_total u v with ordered | ordered
  · exact disjoint_scene_contacts_of_no_tip_cut o (copy ms word) unfolded ordered
      (fun x mem => (empty x mem).imp (·.trans_lt left.1) (right.2.trans_le ·))
  · exact (disjoint_scene_contacts_of_no_tip_cut o (copy ms word) unfolded ordered
      (fun x mem => (empty x mem).imp (·.trans_lt right.1) (left.2.trans_le ·))).symm

/-- Disjoint segments allow an adaptive certificate to propagate the
next physical reflection using only a sample and the tip cuts. -/
theorem same_next_on_tip_cell {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {lo hi u v : ℝ} {a b : Ray}
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (left : u∈Set.Ioo lo hi) (right : v∈Set.Ioo lo hi)
    (empty : ∀ x∈sceneTipCuts o (copy ms word), x≤lo ∨ hi≤x)
    (firstPath : ClosedFollows ms word ⟨o,(1,u)⟩ a)
    (secondPath : ClosedFollows ms word ⟨o,(1,v)⟩ b) :
    (∀ j, (∃ t, ClosedFirst ms a j t) ↔ (∃ t, ClosedFirst ms b j t)) ∧
    ((∀ j t, ¬ClosedContact a (ms j) t) ↔ (∀ j t, ¬ClosedContact b (ms j) t)) :=
  closed_next_step_same_contacts firstPath secondPath (same_contacts_on_tip_cell disjoint left right empty)

/-- Continue a whole open tip cell by proving the first hit of
any one reachable sample in the cell. -/
theorem step_certificate_of_tip_cell {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {lo hi u t : ℝ} {a : Ray} {i : Fin n}
    (disjoint : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (sample : u∈Set.Ioo lo hi)
    (empty : ∀ x∈sceneTipCuts o (copy ms word), x≤lo ∨ hi≤x)
    (path : ClosedFollows ms word ⟨o,(1,u)⟩ a) (first : ClosedFirst ms a i t)
    (tail : SlopeCertificate ms o (word++[i]) (Set.Ioo lo hi)) :
    SlopeCertificate ms o word (Set.Ioo lo hi) :=
  .stepOfContacts path first (fun _ inside => same_contacts_on_tip_cell disjoint sample inside empty) tail

/-- A clear exit from a sample proves a clear exit on the entire
open tip cell reached by the same prefix. -/
theorem clear_certificate_of_tip_cell {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {lo hi u : ℝ} {a : Ray}
    (disjoint : ∀ j k, j≠k → Disjoint (ms j).closedSegment (ms k).closedSegment)
    (sample : u∈Set.Ioo lo hi)
    (empty : ∀ x∈sceneTipCuts o (copy ms word), x≤lo ∨ hi≤x)
    (path : ClosedFollows ms word ⟨o,(1,u)⟩ a) (clear : ∀ j t, ¬ClosedContact a (ms j) t) :
    SlopeCertificate ms o word (Set.Ioo lo hi) :=
  .clearOfContacts path clear (fun _ inside => same_contacts_on_tip_cell disjoint sample inside empty)

/-- At a fixed source, the sign of the intersection numerator
selects one orientation of the two endpoint inequalities. -/
theorem closed_contact_iff_oriented_tip_signs (o : Point) (m : Mirror) (u : ℝ) :
    ClosedContact ⟨o,(1,u)⟩ m (time o m u) ↔
      (0<numerator o m ∧ left o m u≤0 ∧ 0≤right o m u) ∨
      (numerator o m<0 ∧ right o m u≤0 ∧ 0≤left o m u) := by
  have numeratorEq : numerator o m=(m.startPoint.1-o.1)*right o m u-
      (m.endPoint.1-o.1)*left o m u := by
    dsimp [numerator,RaySegmentTest.orient,left,right]
    ring
  constructor
  · intro contact
    obtain ⟨_,_,positive,straddle⟩ := closed_chart_test.mp contact
    rw [time,div_pos_iff] at positive
    rcases positive with ⟨sign,d⟩ | ⟨sign,d⟩
    · have gap : 0<right o m u-left o m u := d
      have reflected : 0>left o m u-right o m u := by linarith only [gap]
      have both := (negative_gap_iff (by rwa [mul_comm] : right o m u*left o m u≤0)).mp reflected
      exact Or.inl ⟨sign,both.1.2,both.1.1⟩
    · have gap : right o m u-left o m u<0 := d
      have both := (negative_gap_iff straddle).mp gap
      exact Or.inr ⟨sign,both.1.2,both.1.1⟩
  · have nonzero (sign : numerator o m≠0) (span : left o m u*right o m u≤0) :
        denominator o m u≠0 := by
      intro same
      have equal : right o m u=left o m u := sub_eq_zero.mp same
      rw [equal] at span
      have zero : left o m u=0 := by
        by_contra different
        exact span.not_gt (mul_self_pos.mpr different)
      rw [equal,zero,mul_zero,mul_zero,sub_zero] at numeratorEq
      exact sign numeratorEq
    rintro (⟨positive,l,r⟩ | ⟨negative,r,l⟩)
    · have within := mul_nonpos_of_nonpos_of_nonneg l r
      have transverse := nonzero positive.ne' within
      have d : 0<denominator o m u :=
        lt_of_le_of_ne (sub_nonneg.mpr (l.trans r)) (Ne.symm transverse)
      exact closed_chart_test.mpr ⟨transverse,rfl,div_pos positive d,within⟩
    · have within := mul_nonpos_of_nonneg_of_nonpos l r
      have transverse := nonzero negative.ne within
      have d : denominator o m u<0 := lt_of_le_of_ne (sub_nonpos.mpr (r.trans l)) transverse
      exact closed_chart_test.mpr ⟨transverse,rfl,div_pos_of_neg_of_neg negative d,within⟩

private theorem affine_le_between {f : Affine} {u v x : ℝ} (ux : u≤x) (xv : x≤v) :
    f.eval x≤max (f.eval u) (f.eval v) := by
  unfold Affine.eval
  by_cases nonnegative : 0≤f.rate
  · exact (add_le_add_right (mul_le_mul_of_nonneg_left xv nonnegative) _).trans (le_max_right _ _)
  · exact (add_le_add_right (mul_le_mul_of_nonpos_left ux (le_of_not_ge nonnegative)) _).trans
      (le_max_left _ _)

private theorem affine_ge_between {f : Affine} {u v x : ℝ} (ux : u≤x) (xv : x≤v) :
    min (f.eval u) (f.eval v)≤f.eval x := by
  unfold Affine.eval
  by_cases nonnegative : 0≤f.rate
  · exact (min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left ux nonnegative) _)
  · exact (min_le_right _ _).trans
      (add_le_add_right (mul_le_mul_of_nonpos_left xv (le_of_not_ge nonnegative)) _)

/-- A single mirror is intersected transversely at positive time
on an interval of slopes in any one launch chart. It cannot create
two separated candidate regions in that chart. -/
theorem closed_contact_slope_interval {o : Point} {m : Mirror} {u v x : ℝ}
    (lo : u≤x) (hi : x≤v)
    (first : ClosedContact ⟨o,(1,u)⟩ m (time o m u))
    (last : ClosedContact ⟨o,(1,v)⟩ m (time o m v)) :
    ClosedContact ⟨o,(1,x)⟩ m (time o m x) := by
  have leftLo := affine_ge_between (f := tipForm o m.startPoint) lo hi
  have leftHi := affine_le_between (f := tipForm o m.startPoint) lo hi
  have rightLo := affine_ge_between (f := tipForm o m.endPoint) lo hi
  have rightHi := affine_le_between (f := tipForm o m.endPoint) lo hi
  simp only [left_formula,right_formula] at leftLo leftHi rightLo rightHi
  simp only [closed_contact_iff_oriented_tip_signs] at first last ⊢
  rcases first with ⟨uPos,uL,uR⟩ | ⟨uNeg,uR,uL⟩ <;>
    rcases last with ⟨vPos,vL,vR⟩ | ⟨vNeg,vR,vL⟩
  · exact Or.inl ⟨uPos,leftHi.trans (max_le uL vL),(le_min uR vR).trans rightLo⟩
  · exact (uPos.not_gt vNeg).elim
  · exact (uNeg.not_gt vPos).elim
  · exact Or.inr ⟨uNeg,rightHi.trans (max_le uR vR),(le_min uL vL).trans leftLo⟩

#print axioms closed_contact_iff_oriented_tip_signs
#print axioms closed_contact_slope_interval
#print axioms step_certificate_of_tip_cell
#print axioms clear_certificate_of_tip_cell
#print axioms scene_tip_cuts_length
#print axioms same_contacts_on_tip_cell
#print axioms same_next_on_tip_cell
#print axioms contact_order_constant
#print axioms disjoint_scene_contacts_of_no_tip_cut

end OMA.S_mo_286155.ObtuseEndpointOnlyCells
