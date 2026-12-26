(* contextual equivalence for STLC *)

From Stdlib Require Import Bool.
From Stdlib Require Import Init.Nat.
From Stdlib Require Import Arith.
From Stdlib Require Import EqNat. Import Nat.
From Stdlib Require Import Lia.
From Stdlib Require Import List. Import ListNotations.

Require Import tactics.
Require Import utils.
Require Import env.

Module STLC_CTX_EQUIV. 

Definition id := nat.

Inductive ty : Type := 
  | TBool : ty
  | TFun : ty -> ty -> ty
.

Inductive tm : Type := 
  | ttrue : tm
  | tfalse : tm
  | tvar : id -> tm
  | tapp : tm -> tm -> tm
  | tabs : tm -> tm
.

Inductive vl : Type :=
  | vbool : bool -> vl
  | vabs  : list vl -> tm -> vl
.

Definition venv := list vl.
Definition tenv := list ty.

#[global] Hint Unfold venv : core.
#[global] Hint Unfold tenv : core.

Inductive has_type : tenv -> tm -> ty -> Prop :=
  | t_true: forall env,
            has_type env ttrue TBool
  | t_false: forall env,
            has_type env tfalse TBool
  | t_var: forall x env T1,
            indexl x env = Some T1 ->
            has_type env (tvar x) T1
  | t_app: forall env f x T1 T2,
            has_type env f (TFun T1 T2) ->
            has_type env x T1 ->
            has_type env (tapp f x) T2
  | t_abs: forall env y T1 T2,
            has_type (T1::env) y T2 -> 
            has_type env (tabs y) (TFun T1 T2)
.

Fixpoint teval(n: nat)(env: venv)(t: tm): option (option vl) :=
  match n with
    | 0 => None
    | S n =>
      match t with
        | ttrue      => Some (Some (vbool true))
        | tfalse     => Some (Some (vbool false))
        | tvar x     => Some (indexl x env)
        | tabs y     => Some (Some (vabs env y))
        | tapp ef ex   =>
          match teval n env ef with
            | None => None
            | Some None => Some None
            | Some (Some (vbool _)) => Some None
            | Some (Some (vabs env2 ey)) =>
              match teval n env ex with
                | None => None
                | Some None => Some None
                | Some (Some vx) =>
                  teval n (vx::env2) ey
              end
          end
      end
  end.

Definition tevaln env e v := exists nm, 
  forall n, n > nm -> teval n env e = Some (Some v).

#[global] Hint Constructors ty: core.
#[global] Hint Constructors tm: core.
#[global] Hint Constructors vl: core.

#[global] Hint Constructors has_type: core.

#[global] Hint Constructors option: core.
#[global] Hint Constructors list: core.

(**
  Rather than two 
  separate definitions for program contexts 
  and context typing
  we put them into one definition (or rather,
  one can view program contexts as a function tm -> tm
  and this definition carves out the well-formed contexts)

  The judgment C : G => T ~~> G' => T'
  means that the filling the program context C 
  with a term of type T in context G yields a 
  term of type T' in context G'. 
*)
Inductive ctx_type : (tm -> tm) -> tenv -> ty -> tenv -> ty -> Prop := 
  | c_id : forall env T,
    ctx_type (fun t => t) env T env T
  | c_abs : forall env T1 T2, 
    ctx_type (fun t => tabs t) (T1 :: env) T2 env (TFun T1 T2)
  | c_appl : forall t2 env T1 T2,
    has_type env t2 T1 -> 
    ctx_type (fun t => tapp t t2) env (TFun T1 T2) env T2
  | c_appr : forall t1 env T1 T2,
    has_type env t1 (TFun T1 T2) -> 
    ctx_type (fun t => tapp t1 t) env T1 env T2
.

Lemma ctx_typing_sane : forall C t env T env' T', 
  ctx_type C env T env' T' -> 
  has_type env t T -> 
  has_type env' (C t) T'.
Proof.
  intros. inversion H; subst; eauto.
Qed. 

Definition kleene_equiv t1 t2 := forall b,
  tevaln [] t1 (vbool b) <-> tevaln [] t2 (vbool b).

(* contextual/observational equivalence *)
Definition ctx_equiv env t1 t2 T := 
  forall C,
  ctx_type C env T [] TBool -> 
  kleene_equiv (C t1) (C t2) 
.

(* 
We build a suitable logical relation: 
v1 and v2 are in the value interpretation of T 
if they are equivalent values of type T 
*)
Fixpoint val_type v1 v2 T : Prop := 
  match v1, v2, T with 
  | (vbool b1), (vbool b2), TBool => b1 = b2
  | (vabs G1 t1), (vabs G2 t2), TFun T1 T2 => 
    (forall vx1 vx2,  
      val_type vx1 vx2 T1 -> 
      exists vy1 vy2, 
      tevaln (vx1 :: G1) t1 (vy1) /\
      tevaln (vx2 :: G2) t2 (vy2) /\
      val_type vy1 vy2 T2)
  | _, _, _ => False
  end
.

Definition exp_type H1 H2 t1 t2 T : Prop := 
  exists v1 v2, 
    tevaln H1 t1 v1 /\
    tevaln H2 t2 v2 /\
    val_type v1 v2 T
.

Definition env_type H1 H2 G : Prop := 
  length H1 = length G /\ 
  length H2 = length G /\ 
  (forall x T,
    indexl x G = Some T -> 
    exists v1 v2,
    indexl x H1 = Some v1 /\ 
    indexl x H2 = Some v2 /\ 
    val_type v1 v2 T)
.

Definition sem_type G t1 t2 T : Prop := 
  forall H1 H2, 
    env_type H1 H2 G -> 
    exp_type H1 H2 t1 t2 T
.

Lemma envt_empty : env_type [] [] [].
Proof.
  split; try split. reflexivity. intros. destruct x;
  simpl in *; discriminate.
Qed.

Lemma envt_extend : forall H1 H2 G v1 v2 T,
  env_type H1 H2 G -> 
  val_type v1 v2 T -> 
  env_type (v1 :: H1) (v2 :: H2) (T :: G).
Proof.
  intros. destruct H as (H1L & H2L & HW). split; try split;
  simpl. rewrite H1L. reflexivity. rewrite H2L. reflexivity.
  intros x U HX. destruct x. simpl in *. inversion HX. 
  subst. exists v1, v2; split; try split; auto.
  simpl in *. specialize (HW x U HX). apply HW.
Qed.

Lemma sem_true : forall G, 
  sem_type G ttrue ttrue TBool.
Proof.
  intros. intros H1 H2 HE. exists (vbool true), (vbool true).
  split. 2: split. 1, 2: exists 10; intros; destruct n; try lia;
  simpl; reflexivity. reflexivity.  
Qed.

Lemma sem_false : forall G,
  sem_type G tfalse tfalse TBool.
Proof.
  intros. intros H1 H2 HE. exists (vbool false), (vbool false).
  split; try split; try reflexivity;
  exists 10; intros; destruct n; try lia; reflexivity.
Qed.

Lemma sem_var : forall x env T1,
  indexl x env = Some T1 -> 
  sem_type env (tvar x) (tvar x) T1.
Proof.
  intros. intros H1 H2 (HL1 & HL2 & HV).
  destruct (HV x T1 H) as (v1 & v2 & HV1 & HV2 & HVT).
  exists v1, v2. split; try split; auto; 
  exists 10; intros; destruct n; try lia; simpl;
  try rewrite HV1; try rewrite HV2; reflexivity.
Qed.

Lemma sem_app : forall env f1 f2 x1 x2 T1 T2,
  sem_type env f1 f2 (TFun T1 T2) ->
  sem_type env x1 x2 T1 ->
  sem_type env (tapp f1 x1) (tapp f2 x2) T2.
Proof.
  intros env f1 f2 x1 x2 T1 T2 HF HX H1 H2 HE. 
  destruct (HF _ _ HE) as (fv1 & fv2 & HFV1 & HFV2 & HFVT).
  simpl in HFVT. destruct fv1; destruct fv2; try contradiction.
  rename l into G1. rename l0 into G2. rename t into t1.
  rename t0 into t2. destruct HFV1 as (nf1 & HFV1).
  destruct HFV2 as (nf2 & HFV2). 
  destruct (HX _ _ HE) as (v1 & v2 & HV1 & HV2 & HVT). 
  destruct HV1 as (nv1 & HV1). destruct HV2 as (nv2 & HV2).
  destruct (HFVT _ _ HVT) as (vy1 & vy2 & HVY1 & HVY2 & HVYT).
  destruct HVY1 as (nvy1 & HVY1). destruct HVY2 as (nvy2 & HVY2).
  exists vy1, vy2. split; try split; auto.
  exists (nf1 + nv1 + nvy1 + 10). intros.
  destruct n; try lia. simpl. rewrite HFV1; try lia.
  rewrite HV1; try lia. rewrite HVY1; try lia; auto. 
  exists (nf2 + nv2 + nvy2 + 10). intros.
  destruct n; try lia. simpl. rewrite HFV2; try lia.
  rewrite HV2; try lia. rewrite HVY2; try lia; auto.
Qed. 

Lemma sem_abs : forall env y1 y2 T1 T2,
  sem_type (T1::env) y1 y2 T2 -> 
  sem_type env (tabs y1) (tabs y2) (TFun T1 T2).
Proof.
  intros. intros H1 H2 HF. unfold sem_type in H. 
  unfold exp_type. exists (vabs H1 y1), (vabs H2 y2).
  split; try split. 1, 2: exists 10; intros; destruct n; try lia; 
  reflexivity. simpl. intros vx1 vx2 HVX1. 
  apply (envt_extend _ _ _ vx1 vx2 T1) in HF. 2: assumption.
  apply (H _ _ HF).
Qed. 

Theorem fundamental : forall G t T,
  has_type G t T -> 
  sem_type G t t T.
Proof.
  intros. induction H.  
  - apply sem_true.
  - apply sem_false.
  - apply sem_var; auto.
  - eapply sem_app; eauto.
  - apply sem_abs; auto.
Qed.  

Lemma congr : forall G t1 t2 T C G' T',
  sem_type G t1 t2 T -> 
  ctx_type C G T G' T' -> 
  sem_type G' (C t1) (C t2) T'.
Proof.
  intros G t1 t2 T C G' T' HT HC. inversion HC; subst.
  - assumption.
  - apply sem_abs. assumption.
  - apply fundamental in H. eapply sem_app; eauto.
  - apply fundamental in H. eapply sem_app; eauto.
Qed.   

(* not diamond since eval is a function *)
Lemma diamond : forall H t v1 v2,
  tevaln H t v1 -> 
  tevaln H t v2 -> 
  v1 = v2.
Proof.
  intros H t v1 v2 (n1 & HE1) (n2 & HE2). 
  specialize (HE1 (S (n1 + n2))).
  specialize (HE2 (S (n1 + n2))).
  assert (S (n1 + n2) > n1) by lia.
  assert (S (n1 + n2) > n2) by lia.
  specialize (HE1 H0). specialize (HE2 H1).
  simpl in *. destruct t; inversion HE1; inversion HE2;
  congruence.
Qed. 

Theorem adequacy : forall t1 t2 T, 
  sem_type [] t1 t2 T -> 
  kleene_equiv t1 t2.
Proof.
  intros. 
  destruct (H _ _ envt_empty) as (v1 & v2 & HV1 & HV2 & HVT).
  split; intros HB; destruct T. 
  - pose proof (diamond _ _ _ _ HV1 HB); subst.
    simpl in *. destruct v2; subst; auto. contradiction.
  - pose proof (diamond _ _ _ _ HV1 HB). subst.
    simpl in *. destruct v2; contradiction.
  - pose proof (diamond _ _ _ _ HV2 HB); subst.
    simpl in *. destruct v1; subst; auto. contradiction.
  - pose proof (diamond _ _ _ _ HV2 HB). subst.
    simpl in *. destruct v1; contradiction.
Qed. 
     
Theorem soundness : forall G t1 t2 T,
  sem_type G t1 t2 T -> 
  ctx_equiv G t1 t2 T.
Proof.
  intros. intros C HC. eapply congr in H; eauto.
  eapply adequacy; eauto.
Qed.

Lemma empty_envt : forall H1 H2,
  env_type H1 H2 [] -> 
  H1 = [] /\ H2 = [].
Proof.
  intros. destruct H as (HL1 & HL2 & HW). 
  inversion HL1. apply length_zero_iff_nil in H0.
  inversion HL2. apply length_zero_iff_nil in H3.
  tauto.
Qed.

Example basic : ctx_equiv [] (tapp (tabs (tvar 0)) ttrue) ttrue TBool.
Proof.
  apply soundness. intros H1 H2 HE. 
  destruct (empty_envt _ _ HE). subst.
  exists (vbool true), (vbool true). split; try split;
  try reflexivity; exists 10; intros; destruct n; try lia;
  destruct (n); try lia; reflexivity.
Qed.

End STLC_CTX_EQUIV.