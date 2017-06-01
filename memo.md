Require Export Tactics.

Check 3 = 3.
Check 3 = 4.

Check forall n : nat, n = 2.

Theorem plus_2_2_is_4 :
  2 + 2 = 4.
Proof. reflexivity.  Qed.

Definition plus_fact : Prop  :=  2 + 2 = 4.
Check plus_fact.
Theorem plus_fact_is_true :
  plus_fact.
Proof. reflexivity.  Qed.

Definition is_three (n : nat) : Prop :=
  n = 3.
Check is_three.
Check (is_three 2).

Definition injective {A B} (f : A -> B) :=
  forall x y : A, f x = f y -> x = y.

Lemma succ_inj : injective S.
Proof.
  intros n m H. inversion H. reflexivity.
Qed.

Check eq.
Check @eq.
Print eq.

Example and_example : 3 + 4 = 7 /\ 2 * 2 = 4.
Proof.
  Print and.
  (* split *)
   apply conj.
  - reflexivity.
  - reflexivity.
Qed.

Lemma and_intro : forall A B : Prop, A -> B -> A /\ B.
Proof.
  intros A B HA HB.
  apply conj. apply HA.
  apply HB.
Qed.

Example and_exercise :
  forall n m : nat, n + m = 0 -> n = 0 /\ m = 0.
Proof.
  intros n m H.
  split.
  - destruct m. 
   + rewrite <- plus_n_O in H. apply H.
   +  rewrite <- plus_n_Sm in H.  inversion H.
  - destruct n.
    + simpl in H.  apply H.
    + simpl in H. inversion H.
Qed.

Check and_intro.
Check conj.

Example and_example' : 3 + 4 = 7 /\ 2 * 2 = 4.
Proof.
  apply and_intro.
  - (* 3 + 4 = 7 *) reflexivity.
  - (* 2 + 2 = 4 *) reflexivity.
Qed.

Locate and_intro.
Locate conj.

Lemma and_example2 :
  forall n m : nat, n = 0 /\ m = 0 -> n + m = 0.
Proof.
  (* WORKED IN CLASS *)
  intros n m H.
  destruct H as [Hn Hm].
  rewrite Hn. rewrite Hm.
  reflexivity.
Qed.

Lemma and_example2' :
  forall n m : nat, n = 0 /\ m = 0 -> n + m = 0.
Proof.
  intros n m [Hn Hm].
  rewrite Hn. rewrite Hm.
  reflexivity.
Qed.


Lemma and_example2'' :
  forall n m : nat, n = 0 -> m = 0 -> n + m = 0.
Proof.
  intros n m Hn Hm.
  rewrite Hn. rewrite Hm.
  reflexivity.
Qed.

Lemma and_example3 :
  forall n m : nat, n + m = 0 -> n * m = 0.
Proof.
  intros n m H.
  assert (H' : n = 0 /\ m = 0).
  { apply and_exercise. apply H. }
  destruct H' as [Hn Hm].
  rewrite Hn. reflexivity.
Qed.

Lemma proj1 : forall P Q : Prop,
  P /\ Q -> P.
Proof.
  intros P Q [HP _].
  apply HP.  Qed.

Lemma proj2 : forall P Q : Prop,
  P /\ Q -> Q.
Proof.
  intros P Q [_ HQ].
  apply HQ.
Qed.

Theorem and_commut : forall P Q : Prop,
  P /\ Q -> Q /\ P.
Proof.
  intros P Q [HP HQ].
  split. apply HQ. apply HP.
Qed.

Theorem and_assoc : forall P Q R : Prop,
  P /\ (Q /\ R) -> (P /\ Q) /\ R.
Proof.
  intros. 
  destruct H as [HP [HQ HR]].
  split.
  - split.
   + apply HP.
   + apply HQ.
 - apply HR.
Qed.

Lemma or_example :
  forall n m : nat, n = 0 \/ m = 0 -> n * m = 0.
Proof.
  (* This pattern implicitly does case analysis on
     [n = 0 \/ m = 0] *)
  intros n m [Hn | Hm].
  - (* Here, [n = 0] *)
    rewrite Hn. reflexivity.
  - (* Here, [m = 0] *)
    rewrite Hm. rewrite <- mult_n_O.
    reflexivity.
Qed.

Lemma or_intro : forall A B : Prop, A -> A \/ B.
Proof.
  intros A B HA.
  apply or_introl.
  (* left. *)
  apply HA.
Qed.

Lemma zero_or_succ :
  forall n : nat, n = 0 \/ n = S (pred n).
Proof.
  intros n. destruct n. 
  - left. reflexivity.
  - right. reflexivity.
Qed.

Lemma mult_eq_0 :
  forall n m, n * m = 0 -> n = 0 \/ m = 0.
Proof.
  intros n m H.
  destruct n. left. reflexivity.
  destruct m. right.  reflexivity.
  simpl in H. 
  inversion H.
Qed.

Theorem or_commut : forall P Q : Prop,                   
  P \/ Q  -> Q \/ P.                                     
Proof.                                                   
 intros P Q [HP|HQ].
 -  right. apply HP.
 -  left.  apply HQ.
Qed.

Module MyNot.

Definition not (P:Prop) := P -> False.

Notation "~ x" := (not x) : type_scope.

Check not.

End MyNot.

Theorem ex_falso_quotibet : forall (P : Prop),
    False -> P.
Proof.
  intros P contra.
  destruct contra.
Qed.

Fact not_implies_our_not : forall (P:Prop),   
  ~ P -> (forall (Q:Prop), P -> Q).           
Proof.                                        
  intros P HPcontra.
  intros Q HP. apply HPcontra in HP. destruct HP.
Qed.

Theorem zero_not_one : ~(0 = 1).                       
Proof.                                                 
  intros contra. inversion contra.                     
Qed.                                                   


Check (0 <> 1).

Theorem zero_not_one' : 0 <> 1.       
Proof.                                
  intros H. inversion H.              
Qed.                                  

Locate not.
Locate "<>".

Theorem not_False :
  ~ False.
Proof.
  unfold not. intros. destruct H.
Qed.

Theorem contradiction_implies_anything : forall P Q : Prop,
  (P /\ ~P) -> Q.
Proof.
  intros P Q [HP HQ]. unfold not in HQ. apply HQ in HP. destruct HP.
Qed.

Theorem double_neg : forall P : Prop,
  P -> ~~P.
Proof.
  intros P HP. unfold not. intros HPF.
 apply HPF in HP. destruct HP.
Qed.

(*
  P ならば ~~P
  ~~P は 「PならばFalse、ならばFalse」と同義である。

  前提としてPであり、
  PならばFalseである。
  よって、前提はFalseとなり、証明終り。
*)

Theorem contrapositive : forall P Q : Prop,
  (P -> Q) -> (~Q -> ~P).
Proof.
  unfold not.
  intros P Q HPQ HQF HP.
  apply HQF. apply HPQ. apply HP.
Qed.

Theorem not_both_true_and_false : forall P : Prop,
  ~ (P /\ ~P).
Proof.
 unfold not.
 intros P [HP HPF].
 apply HPF.
 apply HP.
Qed.

Theorem not_true_is_false : forall b : bool,
  b <> true -> b = false.
Proof.
intros b. unfold not. intros HbF.
destruct b.
- apply ex_falso_quotibet. apply HbF. reflexivity.
- reflexivity.
Qed.

Theorem not_true_is_false' : forall b : bool,
  b <> true -> b = false.
Proof.
 intros b. unfold not.  intros HbF.
 destruct b.
 - exfalso. apply HbF. reflexivity.
 - reflexivity.
Qed.

Lemma True_is_true : True.
Proof. apply I. Qed.
Print True.

Module MyIff.

Definition iff (P Q : Prop) := (P -> Q) /\ (Q -> P).
Notation "P <-> Q" := (iff P Q)
                      (at level 95, no associativity)
                      : type_scope.

End MyIff.

Theorem iff_sym : forall P Q : Prop,
  (P <-> Q) -> (Q <-> P).
Proof.
 intros P Q HPQIFF.
 destruct HPQIFF as [HPQ HQP].
 split.
 apply HQP.
 apply HPQ.
Qed.

Lemma not_true_iff_false : forall b,
  b <> true <-> b = false.
Proof.
 intros b.
 unfold not.
 split.
 - (* b <> true -> b = false. *)
   destruct b.
  + intros HttF. exfalso. apply HttF. reflexivity.
  +  intros HftF. reflexivity.
 - (* b =  true -> b <> false. *)
  destruct b.
  + intros Htf Htt. inversion Htf.
  +  intros Hff Htf. inversion Htf.
Qed.
 


Theorem iff_refl : forall P : Prop,
  P <-> P.
Proof.
  intros P.
  split. intros. apply H. intros. apply H.
Qed.

Theorem iff_trans : forall P Q R : Prop,
  (P <-> Q) -> (Q <-> R) -> (P <-> R).
Proof.
 intros P Q R [HPQ HQP] [HQR HRQ].
 split.  
  - intros HP. apply HPQ in HP. apply HQR in HP. apply HP.
  - intros HR. apply HQP. apply HRQ.  apply HR.
Qed.

Require Import Coq.Setoids.Setoid.

Lemma mult_0 : forall n m, n * m = 0 <-> n = 0 \/ m = 0.
Proof.
  split. 
  - apply mult_eq_0.
 -  apply or_example.
Qed.

Lemma or_assoc :
  forall P Q R : Prop, P \/ (Q \/ R) <-> (P \/ Q) \/ R.
Proof.
  intros P Q R.
  split.
  -  intros [HP|[HQ|HR]].
   + left. left. apply HP.
   + left. right. apply HQ.
   + right. apply HR.
 - intros [[HP|HQ] | HR].
   + left. apply HP.
   + right. left. apply HQ.
   + right. right. apply HR.
Qed.

Lemma mult_0_3 :
  forall n m p, n * m * p = 0 <-> n = 0 \/ m = 0 \/ p = 0.
Proof.
  intros n m p.
  rewrite mult_0. rewrite mult_0. rewrite or_assoc. reflexivity.
Qed.

(** Coq.Setoids.Setoid.をインポートしたら、rewrite ,reflexivity, apply を<->に使うことが出来る。*)
