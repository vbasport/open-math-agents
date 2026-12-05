import ObtusePrefixSlopeCells

namespace OMA.S_mo_286155.ObtuseRotatingRepeatBound

open MirrorTipConventions MirrorEndpointEvents MirrorWordUnfold
open ObtuseReflectingEndpointNeighborhood

private noncomputable def difference (p q : Point) : Point :=
  (p.1-q.1,p.2-q.2)

noncomputable def length₁ (p : Point) : ℝ :=
  |p.1|+|p.2|

private theorem orthogonal_energy (A : Orthogonal) (v : Point) :
    dot (A.apply v) (A.apply v)=dot v v := by
  calc
    _ = (A.a*A.a+A.b*A.b)*(v.1*v.1+(A.sign*A.sign)*(v.2*v.2)) := by
      dsimp [dot,Orthogonal.apply]
      ring
    _ = _ := by rw [A.unit,A.handed,one_mul,one_mul]; rfl

private theorem word_energy (word : List Mirror) (p q : Point) :
    dot (difference (wordPoint word p) (wordPoint word q))
      (difference (wordPoint word p) (wordPoint word q))=dot (difference p q) (difference p q) := by
  have linear : difference (wordPoint word p) (wordPoint word q)=
      (wordLinear word).apply (difference p q) := by
    rw [word_affine word p,word_affine word q]
    apply Prod.ext <;> dsimp [difference,advance,Orthogonal.apply] <;> ring
  rw [linear,orthogonal_energy]

private theorem distance_along (p v : Point) (t : ℝ) (positive : 0≤t) :
    length₁ (difference (advance p v t) p)=t*length₁ v := by
  dsimp [length₁,difference,advance]
  rw [add_sub_cancel_left,add_sub_cancel_left,abs_mul,abs_mul,abs_of_nonneg positive]
  ring

private theorem coordinates_bounded {v w : Point} (same : dot w w=dot v v) :
    |w.1|≤length₁ v ∧ |w.2|≤length₁ v := by
  have upper : dot v v≤(length₁ v)^2 := by
    dsimp [dot,length₁]
    nlinarith only [sq_abs v.1,sq_abs v.2,mul_nonneg (abs_nonneg v.1) (abs_nonneg v.2)]
  have speed : 0≤length₁ v := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have first : |w.1|^2≤(length₁ v)^2 := by
    rw [sq_abs]
    dsimp [dot] at same upper
    nlinarith only [same,upper,sq_nonneg w.2]
  have second : |w.2|^2≤(length₁ v)^2 := by
    rw [sq_abs]
    dsimp [dot] at same upper
    nlinarith only [same,upper,sq_nonneg w.1]
  exact ⟨(sq_le_sq₀ (abs_nonneg _) speed).mp first,(sq_le_sq₀ (abs_nonneg _) speed).mp second⟩

/-- With disjoint mirrors and an initial point on a mirror, every
flight contributes at least the separation scale to the distance
traveled along the unfolded ray, up to the fixed factor between
Euclidean and coordinate lengths. -/
theorem unfolded_distance_grows {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {a z : Ray} {v : Point} {δ : ℝ}
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (path : ClosedFollows ms word a z)
    (speed : dot a.direction a.direction=dot v v)
    (began : ∃ i, a.origin∈(ms i).closedSegment) :
    ∃ t, 0≤t ∧ (word.length:ℝ)*δ≤2*(t*length₁ v) ∧
      wordPoint (word.map ms) z.origin=advance a.origin a.direction t := by
  induction path with
  | nil a =>
    exact ⟨0,le_rfl,by simp,by simp [wordPoint,advance]⟩
  | @hit i s rest a z first tail ih =>
    have nextSpeed : dot (afterHit a (ms i) s).direction (afterHit a (ms i) s).direction=dot v v :=
      (ObtuseReturnPressure.conserve_motion (ms i) a.direction).trans speed
    obtain ⟨t,tPos,lower,unfolded⟩ := ih nextSpeed ⟨i,first.1.2.1⟩
    obtain ⟨j,previous⟩ := began
    have distinct : j≠i := by
      intro same
      subst j
      exact ObtuseProjectionTrimming.no_contact_from_own_segment previous first.1
    have separation := gap j i distinct _ previous _ first.1.2.1
    change δ≤MirrorSeparation.distance a.origin (advance a.origin a.direction s) at separation
    have distance : MirrorSeparation.distance a.origin (advance a.origin a.direction s)=
        s*length₁ a.direction := by
      dsimp [MirrorSeparation.distance,length₁,advance]
      rw [show a.origin.1-(a.origin.1+s*a.direction.1)= -(s*a.direction.1) by ring,
        show a.origin.2-(a.origin.2+s*a.direction.2)= -(s*a.direction.2) by ring,
        abs_neg,abs_neg,abs_mul,abs_mul,abs_of_nonneg first.1.1.le]
      ring
    rw [distance] at separation
    obtain ⟨speedX,speedY⟩ := coordinates_bounded speed
    have firstLower := separation.trans (mul_le_mul_of_nonneg_left (add_le_add speedX speedY) first.1.1.le)
    refine ⟨s+t,add_nonneg first.1.1.le tPos,?_,?_⟩
    · simp only [List.length_cons,Nat.cast_succ]
      dsimp only [length₁] at *
      linarith only [lower,firstLower]
    · rw [List.map_cons,wordPoint,unfolded,ObtuseTwoGlue.image_advance]
      change advance (ObtuseTwoGlue.image (ms i) (advance a.origin a.direction s))
        (reflected (ms i) (reflected (ms i) a.direction)) t=_
      rw [mirror_involution,ObtuseTwoGlue.image_fixes_closed (ms i) _ first.1.2.1]
      apply Prod.ext <;> dsimp [advance] <;> ring

/-- A direct unfolded isometry with nonidentity linear part has
a fixed point. Consecutive copies rotate about that same point. -/
theorem unfolded_rotation_has_center (word : List Mirror)
    (direct : (wordLinear word).sign=1)
    (turned : (wordLinear word).a≠1 ∨ (wordLinear word).b≠0) :
    ∃ c, wordPoint word c=c := by
  let A := wordLinear word
  let t := wordPoint word (0,0)
  let e := 1-A.a
  let d := e*e+A.b*A.b
  have positive : 0<d := by
    rcases turned with near | slope
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr (sub_ne_zero.mpr near.symm)) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr slope)
  let c : Point := ((e*t.1-A.b*t.2)/d,(A.b*t.1+e*t.2)/d)
  refine ⟨c,?_⟩
  rw [word_affine]
  apply Prod.ext
  · change (advance t (A.apply c) 1).1=c.1
    dsimp [advance,Orthogonal.apply,c]
    rw [show A.sign=1 from direct]
    field_simp [positive.ne']
    dsimp [d,e]
    ring
  · change (advance t (A.apply c) 1).2=c.2
    dsimp [advance,Orthogonal.apply,c]
    rw [show A.sign=1 from direct]
    field_simp [positive.ne']
    dsimp [d,e]
    ring

private theorem closed_append {n : ℕ} {ms : Fin n → Mirror} {w u : List (Fin n)}
    {a b c : Ray} (first : ClosedFollows ms w a b) (second : ClosedFollows ms u b c) :
    ClosedFollows ms (w++u) a c := by
  induction first with
  | nil => exact second
  | hit h _ ih => exact .hit h (ih second)

def blocksThrough {α : Type*} (blocks : ℕ → List α) : ℕ → List α
  | 0 => []
  | k+1 => blocksThrough blocks k ++ blocks k

private theorem block_copies_length {α : Type*} (block : List α) (N : ℕ) :
    (blocksThrough (fun _ => block) N).length=N*block.length := by
  induction N with
  | zero => simp [blocksThrough]
  | succ N ih => simp [blocksThrough,ih,Nat.succ_mul]

private theorem coordinate_box_of_disk {x : Point} {R : ℝ} (radius : 0≤R)
    (inside : dot x x≤R^2) : |x.1|≤R ∧ |x.2|≤R := by
  have one : |x.1|^2≤R^2 := by rw [sq_abs]; dsimp [dot] at inside; nlinarith only [inside,sq_nonneg x.2]
  have two : |x.2|^2≤R^2 := by rw [sq_abs]; dsimp [dot] at inside; nlinarith only [inside,sq_nonneg x.1]
  exact ⟨(sq_le_sq₀ (abs_nonneg _) radius).mp one,(sq_le_sq₀ (abs_nonneg _) radius).mp two⟩

/-- Even different blocks can only account for finitely many hits
if all their unfolding maps fix the same point. The bound is uniform
in the launch speed and applies at reflecting mirror tips. -/
theorem common_center_blocks_bound {n : ℕ} {ms : Fin n → Mirror}
    {c : Point} {R δ : ℝ} (radius : 0≤R)
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (orbit : ℕ → Ray) (block : ℕ → List (Fin n)) (N : ℕ)
    (began : ∃ i, (orbit 0).origin∈(ms i).closedSegment)
    (initial : dot (difference (orbit 0).origin c) (difference (orbit 0).origin c)≤R^2)
    (final : dot (difference (orbit N).origin c) (difference (orbit N).origin c)≤R^2)
    (walk : ∀ k<N, ClosedFollows ms (block k) (orbit k) (orbit (k+1)))
    (fixed : ∀ k<N, wordPoint ((block k).map ms) c=c) :
    ((blocksThrough block N).length:ℝ)*δ≤8*R := by
  have cumulative (k : ℕ) (early : k≤N) :
      ClosedFollows ms (blocksThrough block k) (orbit 0) (orbit k) ∧
      wordPoint ((blocksThrough block k).map ms) c=c := by
    induction k with
    | zero => exact ⟨.nil _,rfl⟩
    | succ k ih =>
      have ⟨before,fixBefore⟩ := ih (by omega)
      have index : k<N := by omega
      refine ⟨closed_append before (walk k index),?_⟩
      rw [blocksThrough,List.map_append,ObtuseUnfoldedTarget.wordPoint_append,fixed k index,fixBefore]
  let unfolded := wordPoint ((blocksThrough block N).map ms) (orbit N).origin
  have ⟨path,center⟩ := cumulative N le_rfl
  obtain ⟨time,nonnegative,lower,position⟩ := unfolded_distance_grows gap path rfl began
  have keeps := word_energy ((blocksThrough block N).map ms) (orbit N).origin c
  rw [center] at keeps
  have unfoldDisk : dot (difference unfolded c) (difference unfolded c)≤R^2 := keeps.trans_le final
  obtain ⟨aX,aY⟩ := coordinate_box_of_disk radius initial
  obtain ⟨bX,bY⟩ := coordinate_box_of_disk radius unfoldDisk
  have x := (abs_sub (unfolded.1-c.1) ((orbit 0).origin.1-c.1)).trans (add_le_add bX aX)
  have y := (abs_sub (unfolded.2-c.2) ((orbit 0).origin.2-c.2)).trans (add_le_add bY aY)
  have travel : length₁ (difference unfolded (orbit 0).origin)≤4*R := by
    rw [show unfolded.1-c.1-((orbit 0).origin.1-c.1)=unfolded.1-(orbit 0).origin.1 by ring] at x
    rw [show unfolded.2-c.2-((orbit 0).origin.2-c.2)=unfolded.2-(orbit 0).origin.2 by ring] at y
    dsimp [length₁,difference]
    linarith only [x,y]
  change unfolded=advance (orbit 0).origin (orbit 0).direction time at position
  rw [position,distance_along _ _ _ nonnegative] at travel
  linarith only [lower,travel]

private theorem disk_of_mirror_box {n : ℕ} {ms : Fin n → Mirror} {c : Point}
    {R : ℝ} (radius : 0≤R)
    (box : ∀ i p, p∈(ms i).closedSegment → |p.1-c.1|≤R ∧ |p.2-c.2|≤R)
    {p : Point} (member : ∃ i, p∈(ms i).closedSegment) :
    dot (difference p c) (difference p c)≤(2*R)^2 := by
  obtain ⟨i,onMirror⟩ := member
  obtain ⟨X,Y⟩ := box i p onMirror
  have x := (sq_le_sq₀ (abs_nonneg _) radius).mpr X
  have y := (sq_le_sq₀ (abs_nonneg _) radius).mpr Y
  rw [sq_abs] at x y
  dsimp [dot,difference]
  nlinarith only [x,y,sq_nonneg R]

/-- A return word with a genuine rotation can repeat only a bounded
number of times in a fixed arrangement, regardless of launch point
or angle. -/
theorem rotating_word_finitely_many_copies {n : ℕ} (ms : Fin n → Mirror)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (word : List (Fin n))
    (direct : (wordLinear (word.map ms)).sign=1)
    (turned : (wordLinear (word.map ms)).a≠1 ∨ (wordLinear (word.map ms)).b≠0) :
    ∃ gap R : ℝ, 0<gap ∧ 0<R ∧ ∀ (orbit : ℕ → Ray) (N : ℕ),
      (∃ i, (orbit 0).origin∈(ms i).closedSegment) →
      (∃ j, (orbit N).origin∈(ms j).closedSegment) →
      (∀ k<N, ClosedFollows ms word (orbit k) (orbit (k+1))) →
      (N:ℝ)*(word.length:ℝ)*gap≤8*R := by
  obtain ⟨c,fixed⟩ := unfolded_rotation_has_center (word.map ms) direct turned
  obtain ⟨r,positive,box⟩ := UnboundedCell.closed_mirror_box ms c
  obtain ⟨δ,gapPos,separation⟩ := MirrorSeparation.finite ms different disjoint
  refine ⟨δ,2*r+1,gapPos,by linarith,?_⟩
  intro orbit N began ended path
  have bound := common_center_blocks_bound (c := c) (R := 2*r) (by linarith) separation
    orbit (fun _ => word) N began (disk_of_mirror_box positive box began)
    (disk_of_mirror_box positive box ended) path (fun _ _ => fixed)
  rw [block_copies_length,Nat.cast_mul] at bound
  linarith only [bound]

/-- No infinite reflecting trajectory can consist of nonempty
blocks whose unfolded isometries share a fixed point. -/
theorem no_infinite_common_center_blocks {n : ℕ} (ms : Fin n → Mirror)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (c : Point) (orbit : ℕ → Ray) (block : ℕ → List (Fin n))
    (began : ∀ k, ∃ i, (orbit k).origin∈(ms i).closedSegment)
    (nonempty : ∀ k, block k≠[])
    (walk : ∀ k, ClosedFollows ms (block k) (orbit k) (orbit (k+1)))
    (fixed : ∀ k, wordPoint ((block k).map ms) c=c) : False := by
  obtain ⟨r,nonnegative,box⟩ := UnboundedCell.closed_mirror_box ms c
  obtain ⟨δ,positive,gap⟩ := MirrorSeparation.finite ms different disjoint
  have count (N : ℕ) : N≤(blocksThrough block N).length := by
    induction N with
    | zero => exact Nat.zero_le _
    | succ N ih =>
      have one : 1≤(block N).length := Nat.pos_of_ne_zero
        (fun zero => nonempty N (List.length_eq_zero_iff.mp zero))
      simpa only [blocksThrough,List.length_append] using Nat.add_le_add ih one
  obtain ⟨N,large⟩ := exists_nat_gt (16*r/δ)
  have bound := common_center_blocks_bound (c := c) (R := 2*r) (by linarith) gap orbit block N (began 0)
    (disk_of_mirror_box nonnegative box (began 0)) (disk_of_mirror_box nonnegative box (began N))
    (fun k _ => walk k) (fun k _ => fixed k)
  have cast : (N:ℝ)≤(blocksThrough block N).length := by exact_mod_cast count N
  linarith only [(div_lt_iff₀ positive).mp large,bound,mul_le_mul_of_nonneg_right cast positive.le]

/-- The translation part of an unfolded word must grow at least
linearly in the number of physical reflections, up to an additive
bound for its two physical endpoints. -/
theorem unfolded_translation_lower_bound {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {a z : Ray} {δ R : ℝ} (radius : 0≤R)
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (path : ClosedFollows ms word a z)
    (began : ∃ i, a.origin∈(ms i).closedSegment)
    (initial : dot a.origin a.origin≤R^2) (final : dot z.origin z.origin≤R^2) :
    (word.length:ℝ)*δ≤2*length₁ (wordPoint (word.map ms) (0,0))+8*R := by
  obtain ⟨t,tPos,lower,position⟩ := unfolded_distance_grows gap path rfl began
  let c := wordPoint (word.map ms) (0,0)
  let physical := (wordLinear (word.map ms)).apply z.origin
  have copyNear : dot physical physical≤R^2 := (orthogonal_energy _ _).trans_le final
  obtain ⟨aX,aY⟩ := coordinate_box_of_disk radius initial
  obtain ⟨bX,bY⟩ := coordinate_box_of_disk radius copyNear
  rw [word_affine] at position
  change advance c physical 1=advance a.origin a.direction t at position
  have x := (abs_add_le c.1 (physical.1-a.origin.1)).trans
    (add_le_add_right ((abs_sub _ _).trans (add_le_add bX aX)) |c.1|)
  have y := (abs_add_le c.2 (physical.2-a.origin.2)).trans
    (add_le_add_right ((abs_sub _ _).trans (add_le_add bY aY)) |c.2|)
  have ceiling : length₁ (difference (advance c physical 1) a.origin)≤length₁ c+4*R := by
    dsimp [length₁,difference,advance]
    rw [one_mul,one_mul,add_sub_assoc,add_sub_assoc]
    linarith only [x,y]
  rw [position,distance_along _ _ _ tPos] at ceiling
  linarith only [lower,ceiling]

private theorem difference_triangle (a b c : Point) :
    length₁ (difference a c)≤length₁ (difference a b)+length₁ (difference b c) := by
  have x := abs_add_le (a.1-b.1) (b.1-c.1)
  have y := abs_add_le (a.2-b.2) (b.2-c.2)
  rw [sub_add_sub_cancel] at x y
  dsimp [difference,length₁]
  linarith only [x,y]

private theorem unfolded_difference_bound (word : List Mirror) (p q : Point) :
    length₁ (difference (wordPoint word p) (wordPoint word q))≤2*length₁ (difference p q) := by
  obtain ⟨x,y⟩ := coordinates_bounded (word_energy word p q)
  unfold length₁ at *
  linarith only [x,y]

/-- The total coordinate distance between successive block centers. -/
noncomputable def centerTravel (center : ℕ → Point) : ℕ → ℝ
  | 0 => 0
  | k+1 => centerTravel center k+length₁ (difference (center (k+1)) (center k))

/-- Varying fixed points can produce an unfolded translation only
through the accumulated displacement between the centers. -/
theorem unfolding_translation_bound_by_center_travel {n : ℕ} (ms : Fin n → Mirror)
    (block : ℕ → List (Fin n)) (center : ℕ → Point) (N : ℕ)
    (fixed : ∀ k<N, wordPoint ((block k).map ms) (center k)=center k) :
    length₁ (wordPoint ((blocksThrough block N).map ms) (0,0))≤
      2*length₁ (center N)+2*centerTravel center N+length₁ (center 0) := by
  let word (k : ℕ) := (blocksThrough block k).map ms
  let image (k : ℕ) := wordPoint (word k) (center k)
  have each (k : ℕ) (early : k<N) :
      length₁ (difference (image (k+1)) (image k))≤2*length₁ (difference (center (k+1)) (center k)) := by
    have previous : wordPoint (word (k+1)) (center k)=image k := by
      dsimp [word,image,blocksThrough]
      rw [List.map_append,ObtuseUnfoldedTarget.wordPoint_append,fixed k early]
    rw [←previous]
    exact unfolded_difference_bound _ _ _
  have total (k : ℕ) (early : k≤N) : length₁ (difference (image k) (center 0))≤2*centerTravel center k := by
    induction k with
    | zero => simp [image,word,blocksThrough,wordPoint,centerTravel,length₁,difference]
    | succ k ih =>
      have triangle := difference_triangle (image (k+1)) (image k) (center 0)
      have increment := each k (by omega)
      have before := ih (by omega)
      rw [centerTravel]
      linarith only [triangle,increment,before]
  let translation := wordPoint (word N) (0,0)
  have towardEnd := unfolded_difference_bound (word N) (0,0) (center N)
  change length₁ (difference translation (image N))≤2*length₁ (difference (0,0) (center N)) at towardEnd
  have radius : length₁ (difference (0,0) (center N))=length₁ (center N) := by
    simp [length₁,difference]
  rw [radius] at towardEnd
  have circle := (total N le_rfl)
  have triangle := difference_triangle translation (image N) (center 0)
  have fromOrigin := difference_triangle translation (center 0) (0,0)
  simp only [show ∀ w : Point, difference w (0,0)=w by intro w; cases w; simp [difference]] at fromOrigin
  change length₁ translation≤_
  linarith only [triangle,fromOrigin,towardEnd,circle]

/-- If a physical itinerary is factored into blocks that each
fix a center, the centers must travel far enough to account for
the growth of the unfolded ray. With bounded centers and bounded
physical endpoints, this imposes a linear lower bound on their
cumulative movement as the reflection count increases. -/
theorem physical_blocks_require_center_travel {n : ℕ} {ms : Fin n → Mirror}
    {δ R : ℝ} (radius : 0≤R)
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (orbit : ℕ → Ray) (block : ℕ → List (Fin n)) (center : ℕ → Point) (N : ℕ)
    (began : ∃ i, (orbit 0).origin∈(ms i).closedSegment)
    (initial : dot (orbit 0).origin (orbit 0).origin≤R^2)
    (final : dot (orbit N).origin (orbit N).origin≤R^2)
    (walk : ∀ k<N, ClosedFollows ms (block k) (orbit k) (orbit (k+1)))
    (fixed : ∀ k<N, wordPoint ((block k).map ms) (center k)=center k) :
    ((blocksThrough block N).length:ℝ)*δ≤
      4*centerTravel center N+4*length₁ (center N)+2*length₁ (center 0)+8*R := by
  have finitePath (k : ℕ) (early : k≤N) :
      ClosedFollows ms (blocksThrough block k) (orbit 0) (orbit k) := by
    induction k with
    | zero => exact .nil _
    | succ k ih => exact closed_append (ih (by omega)) (walk k (by omega))
  have lower := unfolded_translation_lower_bound radius gap (finitePath N le_rfl) began initial final
  have upper := unfolding_translation_bound_by_center_travel ms block center N fixed
  linarith only [lower,upper]

#print axioms physical_blocks_require_center_travel
#print axioms unfolding_translation_bound_by_center_travel
#print axioms unfolded_translation_lower_bound
#print axioms no_infinite_common_center_blocks
#print axioms common_center_blocks_bound
#print axioms rotating_word_finitely_many_copies
#print axioms unfolded_distance_grows
#print axioms unfolded_rotation_has_center

end OMA.S_mo_286155.ObtuseRotatingRepeatBound
