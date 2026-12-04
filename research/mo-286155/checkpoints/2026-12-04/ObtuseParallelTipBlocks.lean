import ObtuseParallelTipSigns

namespace OMA.S_mo_286155.ObtuseParallelTipBlocks

open TrapezoidBase MirrorFrame MirrorWordUnfold MirrorSlopePaths MirrorSlopeSigns
open MirrorClearPath MirrorEndpointEvents MirrorTipConventions MirrorEndpointPerturbation ObtuseWedgePhase
open ObtuseUnfoldedTarget ObtuseReflectingEndpointNeighborhood ObtuseJointTipPerturbation
open ObtuseJointEscapeWords ObtuseParallelTipSigns

private theorem copy_append {n : ℕ} (ms : Fin n → Mirror) (before after : List (Fin n)) (i : Fin n) :
    copy ms (before++after) i=(frame (before.map ms)).mirror (copy ms after i) := by
  have compose (p : Point) : (frame ((before++after).map ms)).point p=
      (frame (before.map ms)).point ((frame (after.map ms)).point p) := by
    rw [frame_point,frame_point,frame_point,List.map_append,wordPoint_append]
  unfold copy
  change Mirror.mk _ _ _=Mirror.mk _ _ _
  simp only [Frame.mirror,compose]

private theorem tip_factor_in_frame (F : Frame) (m : Mirror)
    {o p : Point} {h u k v T t : ℝ} (axis : k≠0)
    (vel : F.vector (k,v)=(h,u)) (position : F.point (advance p (k,v) t)=advance o (h,u) T) :
    tipFactor o (F.mirror m) h u T=(F.sign*F.scaleSq*h/k)*tipFactor p m k v t := by
  have rate : lineRate (F.mirror m) h u=(F.sign*F.scaleSq)*lineRate m k v := by
    have determinant := vector_det F (k,v) m.tangent
    rw [vel] at determinant
    simpa only [lineRate,map_tangent,Prod.fst,Prod.snd] using determinant
  have start : advance o (h,u) T=(F.mirror m).startPoint ↔ advance p (k,v) t=m.startPoint := by
    rw [←position]
    change F.point (advance p (k,v) t)=F.point m.startPoint ↔ _
    exact ⟨fun eq => point_inj F eq,congrArg F.point⟩
  have constant : (F.sign*F.scaleSq*h/k)*k=F.sign*F.scaleSq*h := div_mul_cancel₀ _ axis
  by_cases exactStart : advance p (k,v) t=m.startPoint
  · rw [tipFactor,if_pos (start.mpr exactStart),tipFactor,if_pos exactStart,rate]
    calc
      _ = ((F.sign*F.scaleSq*h/k)*k)*lineRate m k v := by rw [constant]; ring
      _ = _ := by ring
  · rw [tipFactor,if_neg (mt start.mp exactStart),tipFactor,if_neg exactStart,rate]
    calc
      _ = -(((F.sign*F.scaleSq*h/k)*k)*lineRate m k v) := by rw [constant]; ring
      _ = _ := by ring

private theorem translated_scaled_tip_list {tips : List (ℝ × ℝ)} {T μ : ℝ}
    (compatible : ¬AlternatingTipSigns tips) :
    ¬AlternatingTipSigns (tips.map (fun p => (T+p.1,μ*p.2))) := by
  rintro ⟨_,pMem,_,qMem,_,rMem,first,second,outer,inner⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp pMem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp qMem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rMem
  dsimp only at first second outer inner
  refine compatible ⟨p,hp,q,hq,r,hr,by linarith only [first],by linarith only [second],?_,?_⟩
  · have product : 0<(μ*μ)*(p.2*r.2) := by nlinarith only [outer]
    exact pos_of_mul_pos_right product (mul_self_nonneg μ)
  · have product : (μ*μ)*(p.2*q.2)<0 := by nlinarith only [inner]
    rw [mul_comm] at product
    exact neg_of_mul_neg_left product (mul_self_nonneg μ)

/-- Appending a locally recorded block translates all its tip times
by the time of entry and scales all its tip signs by one common factor. -/
theorem append_recorded_block {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T t : ℝ} {before word : List (Fin n)} {a z : Ray}
    {priorFlights blockFlights : List (@Flight n)} {priorTips blockTips : List (ℝ × ℝ)}
    (axis : h≠0) (localAxis : a.direction.1≠0)
    (earlier : RecordedPrefix ms o h u before a T priorFlights priorTips)
    (block : RecordedPrefix ms a.origin a.direction.1 a.direction.2 word z t blockFlights blockTips) :
    let F := frame (before.map ms)
    let μ := F.sign*F.scaleSq*h/a.direction.1
    ∃ flights, RecordedPrefix ms o h u (before++word) z (T+t) flights
      ((blockTips.map (fun p => (T+p.1,μ*p.2)))++priorTips) := by
  let F := frame (before.map ms)
  let μ := F.sign*F.scaleSq*h/a.direction.1
  have state := earlier.checkpoint axis
  have origin : F.point a.origin=advance o (h,u) T := congrArg Ray.origin state.ray_eq
  have vel : F.vector (a.direction.1,a.direction.2)=(h,u) := by
    rw [Prod.eta]
    exact congrArg Ray.direction state.ray_eq
  have transport (τ : ℝ) :
      F.point (advance a.origin (a.direction.1,a.direction.2) τ)=advance o (h,u) (T+τ) := by
    rw [map_advance,origin,vel]
    apply Prod.ext <;> dsimp only [advance] <;> ring
  change ∃ flights, RecordedPrefix ms o h u (before++word) z (T+t) flights
    ((blockTips.map (fun p => (T+p.1,μ*p.2)))++priorTips)
  induction block with
  | nil =>
    have same : (⟨a.origin,(a.direction.1,a.direction.2)⟩ : Ray)=a := by cases a; simp
    exact ⟨priorFlights,by simpa only [same,List.append_nil,List.map_nil,List.nil_append,add_zero] using earlier⟩
  | @interior word z time s i flights tips _ first hit ih =>
    obtain ⟨prior,history⟩ := ih
    have next := RecordedPrefix.interior history first hit
    refine ⟨⟨before++word,i,T+time,T+time+s⟩::prior,?_⟩
    simpa only [List.append_assoc,add_assoc] using next
  | @tip word z time s i flights tips _ first tip ih =>
    obtain ⟨prior,history⟩ := ih
    have next := RecordedPrefix.tip history first tip
    have sign : tipFactor o (copy ms (before++word) i) h u (T+time+s)=
        μ*tipFactor a.origin (copy ms word i) a.direction.1 a.direction.2 (time+s) := by
      rw [copy_append,add_assoc]
      exact tip_factor_in_frame F _ localAxis vel (transport _)
    rw [sign] at next
    refine ⟨⟨before++word,i,T+time,T+time+s⟩::prior,?_⟩
    simpa only [List.append_assoc,add_assoc,List.map_cons,List.cons_append] using next

/-- A single run between the parallel mirrors contributes no
alternating triple to the original launch's tip constraints, even
when earlier tilted reflections rotated its unfolded chart. -/
theorem parallel_block_has_no_alternating_tip_triple {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T H K : ℝ} {before word : List (Fin n)} {a z : Ray} {count : ℕ}
    {C D : Fin n} {priorFlights : List (@Flight n)} {priorTips : List (ℝ × ℝ)}
    (axis : h≠0) (localAxis : a.direction.1≠0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (earlier : RecordedPrefix ms o h u before a T priorFlights priorTips)
    (block : CountedTipPrefix ms a word z count) (caps : ∀ i∈word, i=C ∨ i=D) :
    ∃ (t : ℝ) (flights : List (@Flight n)) (blockTips : List (ℝ × ℝ)),
      RecordedPrefix ms o h u (before++word) z (T+t) flights (blockTips++priorTips) ∧
      blockTips.length=count ∧ ¬AlternatingTipSigns blockTips := by
  have localPath : CountedTipPrefix ms ⟨a.origin,(a.direction.1,a.direction.2)⟩ word z count := by
    have same : (⟨a.origin,(a.direction.1,a.direction.2)⟩ : Ray)=a := by cases a; simp
    rw [same]
    exact block
  obtain ⟨t,localFlights,localTips,record,length⟩ := record_counted_prefix localPath
  have compatible : ¬AlternatingTipSigns localTips := by
    by_cases few : count≤2
    · exact two_tips_do_not_alternate (by omega)
    have many : 3≤word.length := by
      have bound := counted_tips_le_length block
      omega
    have flat (i : Fin n) (member : i∈word) : ∃ y, base (ms i) y := by
      rcases caps i member with rfl | rfl
      · exact ⟨H,nearLine⟩
      · exact ⟨K,farLine⟩
    have vertical : a.direction.2≠0 := by
      intro zero
      have follows := block.follows
      cases follows with
      | nil => simp at many
      | @hit i s rest _ _ first _ =>
        obtain ⟨y,line⟩ := flat i (by simp)
        have tangent : (ms i).tangent.2=0 := by simp [Mirror.tangent,line.1,line.2]
        exact first.1.2.2 (by simp [Mirror.sideRate,tangent,zero])
    obtain ⟨X,nearCore,farCore⟩ := three_parallel_contacts_share_abscissa nearLine farLine localAxis
      block.follows many caps
    have core (i : Fin n) (member : i∈word) : InteriorAbscissa (ms i) X := by
      rcases caps i member with rfl | rfl
      · exact nearCore
      · exact farCore
    exact horizontal_word_tip_signs_do_not_alternate localAxis vertical different disjoint record flat core
  let F := frame (before.map ms)
  let μ := F.sign*F.scaleSq*h/a.direction.1
  obtain ⟨flights,combined⟩ := append_recorded_block axis localAxis earlier record
  exact ⟨t,flights,localTips.map (fun p => (T+p.1,μ*p.2)),combined,
    by simpa only [List.length_map] using length,translated_scaled_tip_list compatible⟩

private theorem extend_record_by_counted_block {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T : ℝ} {before word : List (Fin n)} {a z : Ray} {count : ℕ}
    {priorFlights : List (@Flight n)} {priorTips : List (ℝ × ℝ)}
    (earlier : RecordedPrefix ms o h u before a T priorFlights priorTips)
    (block : CountedTipPrefix ms a word z count) :
    ∃ t flights tips, RecordedPrefix ms o h u (before++word) z t flights (tips++priorTips) ∧
      tips.length=count := by
  induction block with
  | nil => exact ⟨T,priorFlights,[],by simpa using earlier,rfl⟩
  | interior _ first hit ih =>
    obtain ⟨t,flights,tips,record,length⟩ := ih
    exact ⟨_,_,tips,by simpa only [List.append_assoc] using record.interior first hit,length⟩
  | tip _ first tip ih =>
    obtain ⟨t,flights,tips,record,length⟩ := ih
    exact ⟨_,_,_::tips,by simpa only [List.cons_append,List.append_assoc] using record.tip first tip,
      by simp only [List.length_cons,length]⟩

private theorem extend_record_without_tips {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T : ℝ} {before word : List (Fin n)} {a z : Ray}
    {priorFlights : List (@Flight n)} {priorTips : List (ℝ × ℝ)}
    (earlier : RecordedPrefix ms o h u before a T priorFlights priorTips)
    (block : CountedTipPrefix ms a word z 0) :
    ∃ t flights, RecordedPrefix ms o h u (before++word) z t flights priorTips := by
  obtain ⟨t,flights,added,record,length⟩ := extend_record_by_counted_block earlier block
  rw [List.length_eq_zero_iff.mp length,List.nil_append] at record
  exact ⟨t,flights,record⟩

private theorem append_closed_follows {n : ℕ} {ms : Fin n → Mirror}
    {w₁ w₂ : List (Fin n)} {a b c : Ray}
    (left : ClosedFollows ms w₁ a b) (right : ClosedFollows ms w₂ b c) :
    ClosedFollows ms (w₁++w₂) a c := by
  induction left with
  | nil => exact right
  | hit first _ ih => exact .hit first (ih right)

open ObtuseExceptionalEscapeSources MirrorDoubleTip ObtuseFarTargetSource MirrorSeparation

/-- If an escape's tip hits are confined to a parallel run,
its complete record has no alternating triple, including when
interior reflections precede and follow that run. -/
theorem escape_with_tips_in_parallel_block_has_compatible_record {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T H K : ℝ} {before word after : List (Fin n)} {a b z : Ray} {count : ℕ}
    {C D : Fin n} {priorFlights : List (@Flight n)}
    (axis : h≠0) (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (earlier : RecordedPrefix ms o h u before a T priorFlights [])
    (block : CountedTipPrefix ms a word b count) (caps : ∀ i∈word, i=C ∨ i=D)
    (tail : CountedTipPrefix ms b after z 0)
    (finalMoving : z.direction≠(0,0)) (final : ∀ i t, ¬ClosedContact z (ms i) t) :
    ∃ t flights tips, RecordedPrefix ms o h u ((before++word)++after) z t flights tips ∧
      ¬AlternatingTipSigns tips := by
  by_cases vertical : a.direction.1=0
  · have short : word.length≤1 := by
      have escape : EscapesWithReflectingTips ms a :=
        ⟨word++after,z,append_closed_follows block.follows tail.follows,finalMoving,final⟩
      cases block.follows with
      | nil => simp
      | @hit i t rest _ b first remaining =>
        cases remaining with
        | nil => simp
        | @hit j s rest _ _ second _ =>
          have flat (k : Fin n) (member : k∈i::j::rest) : ∃ y, base (ms k) y := by
            rcases caps k member with rfl | rfl
            · exact ⟨H,nearLine⟩
            · exact ⟨K,farLine⟩
          obtain ⟨y,line₁⟩ := flat i (by simp)
          obtain ⟨k,line₂⟩ := flat j (by simp)
          exact (vertical_two_horizontal_contacts_cannot_escape vertical line₁ line₂ disjoint first second escape).elim
    obtain ⟨t,flights,tips,record,length⟩ := extend_record_by_counted_block earlier block
    have few : tips.length≤2 := by
      have bound := counted_tips_le_length block
      omega
    rw [List.append_nil] at record
    obtain ⟨stop,trace,whole⟩ := extend_record_without_tips record tail
    exact ⟨stop,trace,tips,whole,two_tips_do_not_alternate few⟩
  · obtain ⟨t,flights,tips,record,_,compatible⟩ := parallel_block_has_no_alternating_tip_triple axis vertical
      nearLine farLine different disjoint earlier block caps
    rw [List.append_nil] at record
    obtain ⟨stop,trace,whole⟩ := extend_record_without_tips record tail
    exact ⟨stop,trace,tips,whole,compatible⟩

/-- When all exact tip hits lie in one run between the parallel
mirrors, perturbing the source and launch makes the same entire
escape itinerary hit only mirror interiors. -/
theorem escape_with_tips_in_parallel_block_perturbs_to_interior {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T H K : ℝ} {before word after : List (Fin n)} {a b z : Ray} {count : ℕ}
    {C D : Fin n} {priorFlights : List (@Flight n)} (axis : h≠0)
    (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (outside : ∀ i, o∉(ms i).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (earlier : RecordedPrefix ms o h u before a T priorFlights [])
    (block : CountedTipPrefix ms a word b count) (caps : ∀ i∈word, i=C ∨ i=D)
    (tail : CountedTipPrefix ms b after z 0)
    (finalMoving : z.direction≠(0,0)) (final : ∀ i t, ¬ClosedContact z (ms i) t) :
    ∃ A B, A≠0 ∧ HoldsNear 0 (fun e => 0<e → ∃ w,
      ClearPrefix ms (shiftedLaunch o h u A B e) ((before++word)++after) w ∧
      (∀ k t, ¬ClosedContact w (ms k) t) ∧
      EscapesWithReflectingTips ms (shiftedLaunch o h u A B e) ∧
      Escapes ms (shiftedLaunch o h u A B e)) := by
  obtain ⟨_,_,_,record,compatible⟩ := escape_with_tips_in_parallel_block_has_compatible_record axis nearLine
    farLine different disjoint earlier block caps tail finalMoving final
  exact joint_recorded_escape_without_alternating_tips axis outside different disjoint record compatible final

#print axioms escape_with_tips_in_parallel_block_perturbs_to_interior

/-- An exceptional escape amid generic traps cannot have all of its
tip reflections confined to a single run on the parallel pair. -/
theorem escape_near_generic_traps_needs_tip_outside_parallel_block {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {h u T H K ρ : ℝ} {before word after : List (Fin n)} {a b z : Ray} {count : ℕ}
    {C D : Fin n} {priorFlights : List (@Flight n)} (pos : 0<ρ)
    (axis : h≠0) (nearLine : base (ms C) H) (farLine : base (ms D) K)
    (outside : ∀ i, o∉(ms i).closedSegment)
    (different : ∀ i j, i≠j → DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearTrap : ∀ q, distance q o<ρ → (∀ B, ∀ pair∈doubleTipRays ms B, ¬OnSourceRay q pair) →
      ∀ w : Point, ¬EscapesWithReflectingTips ms ⟨q,w⟩)
    (earlier : RecordedPrefix ms o h u before a T priorFlights [])
    (block : CountedTipPrefix ms a word b count) (caps : ∀ i∈word, i=C ∨ i=D)
    (tail : CountedTipPrefix ms b after z 0)
    (finalMoving : z.direction≠(0,0)) (final : ∀ i t, ¬ClosedContact z (ms i) t) : False := by
  obtain ⟨_,_,_,record,compatible⟩ := escape_with_tips_in_parallel_block_has_compatible_record axis nearLine
    farLine different disjoint earlier block caps tail finalMoving final
  exact compatible
    (escape_near_generic_traps_needs_alternating_tips pos axis outside different disjoint nearTrap record final)

#print axioms escape_with_tips_in_parallel_block_has_compatible_record
#print axioms parallel_block_has_no_alternating_tip_triple
#print axioms escape_near_generic_traps_needs_tip_outside_parallel_block
#print axioms append_recorded_block

end OMA.S_mo_286155.ObtuseParallelTipBlocks
