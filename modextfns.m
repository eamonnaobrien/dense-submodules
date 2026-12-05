// modextfns.m -- Ext machinery provided by the Derek Holt 

// Changes: G := Group(M) in ExtM; definitions written as package functions.

function ExtM(M, N : sglimit := 100000, F := 0 )
// M,N KG-modules. Return Ext(M,N)
  local G, MN, mats, Z1, B1, d,  phi, sg, gpos, rho, m, nr;

  G := Group(M);
  MN := HomMod(M,N);
  d := Dimension(MN);
  if F cmpne 0 then //then assume F := FPGroup(G)
    mats := [ ActionGenerator(MN, i) : i in [1..Nagens(MN)] ];
    F := FPGroup(G);
    Z1 := Nullspace( ComplementEquationsMatrix( GModule(F, mats) ) );
  elif (Type(G) eq GrpPerm or Type(G) eq GrpMat) and #G gt sglimit then
    //need to use strong generators for FPGroup.
    F,phi := FPGroupStrong(G);
    sg := [ phi(F.i) : i in [1..Ngens(F)] ];
    gpos := [ Position(sg, G.i) : i in [1..Ngens(G)] ];
    rho := Representation(MN);
    mats := [ rho(s) : s in sg ];
    Z1 := Nullspace( ComplementEquationsMatrix( GModule(F, mats) ) );
    //only want bit of nullspace corresponding to original generators
    m := Matrix( Basis(Z1) );
    nr := Nrows(m);
    m := HorizontalJoin( [ ExtractBlock(m, 1, (p-1)*d+1, nr, d) : p in gpos] ); 
    Z1 := Image(m);
  else
    mats := [ ActionGenerator(MN, i) : i in [1..Nagens(MN)] ];
    F := FPGroup(G);
    Z1 := Nullspace( ComplementEquationsMatrix( GModule(F, mats) ) );
  end if;
  mats := [ ActionGenerator(MN, i) : i in [1..Nagens(MN)] ];
  B1 := Image( HorizontalJoin([x - 1: x in mats]) );
  return quo< Z1 | B1 >;
end function;

function ModuleExtension(M, N, e, rho)
//Module extension EM of N by M corresponding to e in E,rho:=ExtM(M,N).
//return also morphisms N->EM and EM->N
  local dm, dn, d, V, mg, ng, G, K, EM, m1, m2, nselt;
  G := Group(M);
  K := BaseRing(M);
  dm := Dimension(M); dn := Dimension(N);
  d := dm*dn;
  mg := ActionGenerators(M);
  ng := ActionGenerators(N);
  nselt := ElementToSequence(e @@ rho);
  V := RSpace(K,d);
  genims := [ V!(nselt[(i-1)*d+1 .. i*d]) : i in [1..#mg] ];
  EM := GModule(G, [
      VerticalJoin( HorizontalJoin( mg[i], mg[i] * Matrix(dm, dn, genims[i]) ),
                    HorizontalJoin( ZeroMatrix(K, dn, dm), ng[i] ) ) :
           i in [1..#mg] ] );
  m1 :=AHom(N,EM)!hom< N->EM | [EM.(dm+i) : i in [1..dn]] >;
  m2 :=AHom(EM,M)!hom< EM->M | [ M.i : i in [1..dm]] cat [M!0 : i in [1..dn]] >;
  return EM, m1, m2;
end function;

function IdentifyModuleExtension(E, M, N, proj, inj, ext, rho)
/* 0 --inj--> E --proj--> M --> 0 should be a short exact sequence of
 * KG-modules for a field K
 * Let M = Image(proj) and N = ker(proj), inj: N -> E
 * Then ext, rho should be result of call of Ext(M,N).
 * Return element of ext represented by E
*/
  //M := Image(proj); N := Kernel(proj);
  dM := Dimension(M); dN := Dimension(N);
//  assert forall{i : i in [1..dM] | (M.i @@ proj) @ proj eq M.i};  // proj has a section-consistent lift
//  assert forall{i : i in [1..dN] | (N.i @ inj) @ proj eq E!0};    // im(inj) ⊆ ker(proj)
  G := Group(E);
  ng := Type(G) eq GrpPC select NPCGenerators(G) else Ngens(G);
  AG := ActionGenerators(E);
  //find nice basis of E to get matrices in nice form
  basM := Basis(M); basN := Basis(N);
  V := VectorSpace(E);
  newbas := [bm @@ proj : bm in basM] cat [bn @ inj : bn in basN];
  nbmat := Matrix(newbas);
  AGnb := [nbmat*x*nbmat^-1 : x in AG];
  //Compute images of generators of G in Hom(M,N)
  V := VectorSpace(BaseRing(E), ng*dM*dN);
  AGM := [ExtractBlock(AGnb[i],1,1,dM,dM) : i in [1..ng] ];
  Z1im := V!&cat[ Eltseq(AGM[i]^-1*ExtractBlock(AGnb[i],1,dM+1,dM,dN)) :
                                                            i in [1..ng] ];
  W := Domain(rho);
  assert Z1im in W; 
  return(rho(Z1im));
end function;

function HasComp(EM, N)
/* N submodule of EM, inj:N->EM. Does N have complement? If so return one
 * But this function exists already!
 */
  local inj, M, p, dn, dm, G, genims, ibm, agm, agem, mat, MN, mats, B1mat,
        sol, comp;
  inj := Morphism(N, EM);
  M, p := quo< EM | inj(N) >;
  dn := Dimension(N);
  dm := Dimension(M);
  G := Group(EM);
  genims := [];
        //will images of G.i in Hom(M,N) to define cocycle corresponding to M
  ibm := Matrix([ M.i @@ p : i in [1..dm]]); //inverse images in ME of basis of M
  for i in [1..Ngens(G)] do
    agm := ActionGenerator(M, i);
    agem := ActionGenerator(EM, i);
    mat := [];
    for j in [1..dm] do
      Append( ~mat, (ibm[j] * agem - agm[j] * ibm) @@ inj );
    end for;
    mat := agm^-1 * Matrix(mat);
    genims cat:= Eltseq(mat);
  end for;
  genims := Vector(genims);
  MN := HomMod(M, N);
  mats := [ ActionGenerator(MN, i) : i in [1..Nagens(MN)] ];
  B1mat :=  HorizontalJoin([x - 1: x in mats]);
  if not genims in Image(B1mat) then
    return false, _;
  end if;
  sol := Matrix(dm, dn, Solution(B1mat,genims) );
  comp := sub< EM | [ EM!ibm[i] - (Vector(M.i) * sol) @ inj : i in [1..dm] ] >;
  return true, comp;
end function;

function ModExtSubmod(M, MS, N)
/* MS < M, restriction map Ext(M,N) -> Ext(MS,N) */
  dn := Dimension(N);
  dm := Dimension(M);
  dms := Dimension(MS);
  extM, rhoM := Ext(M,N);
  extMS, rhoMS := Ext(MS,N);
  bas := Basis(extM);
  imbas := [];
  for e in bas do
    Me, inj, proj := ModuleExtension(M,N,e,rhoM);
    MSe := MS @@ proj;
    injr :=AHom(N,MSe)!hom< N->MSe | [inj(N.i) : i in [1..dn]] >;
    projr :=AHom(MSe,MS)!hom< MSe->MS | [proj(MSe.i) : i in [1..dn+dms]] >;
    Append(~imbas,
        IdentifyModuleExtension(MSe, MS, N, projr, injr, extMS, rhoMS)
    );
  end for;
  return hom< extM -> extMS | imbas >;
end function;

function MHomOnExt(alph,M1,M2,N,ext1,rho1,ext2,rho2)
/* Given G-Homomorphism alph:M1->M2, calculate induced homomorphism ext2->ext1,
 * where ext1,rho1 = Ext(M1,N), ext2,rho2 = Ext(M2,N)
 */
  dm1 := Dimension(M1); dm2 := Dimension(M2); dn := Dimension(N);
  G := Group(M1);
  ng := Type(G) eq GrpPC select NPCGenerators(G) else Ngens(G);
  basims := [];
  for b in Basis(ext2) do
    zb := b @@ rho2;
    zbm := [Hom(M2,N)![zb[j]:j in [dm2*dn*(i-1)+1..dm2*dn*i]] : i in [1..ng]];
    zbim := &cat[
     Eltseq(Matrix([((M1.j)@alph)*zbm[i] :j in [1..dm1]]))  : i in [1..ng]];
    Append(~basims, zbim@rho1);
  end for;
  return Hom(ext2,ext1)!basims;
end function;

function NHomOnExt(beta,M,N1,N2,ext1,rho1,ext2,rho2)
/* Given G-Homomorphism beta:N1->N2, caleculate induced homomorphism ext1->ext2,
 * where ext1,rho1 = Ext(M,N1), ext2,rho2 = Ext(M,N2)
 */
  dm := Dimension(M); dn1 := Dimension(N1); dn2 := Dimension(N2);
  G := Group(M);
  ng := Type(G) eq GrpPC select NPCGenerators(G) else Ngens(G);
  basims := [];
  for b in Basis(ext1) do
    zb := b @@ rho1;
    zbm := [Hom(M,N1)![zb[j]:j in [dm*dn1*(i-1)+1..dm*dn1*i]] : i in [1..ng]];
    zbim := &cat[
     Eltseq(Matrix([ ((M.j)*zbm[i])@beta :j in [1..dm]]))  : i in [1..ng]];
    Append(~basims, zbim@rho2);
  end for;
  return Hom(ext1,ext2)!basims;
end function;
 
/* example

> G:=TransitiveGroup(24,5000);
> P := PermutationModule(G,GF(3));        
> S:=CompositionSeries(P);
> N:=S[6]; N; 
GModule N of dimension 6 over GF(3)
> M, proj := quo<P|N>; 
> inj := Morphism(N,P);
> ext, rho := Ext(M,N);
> ext;
Full Vector space of degree 4 over GF(3)
> IdentifyModuleExtension(P, M, N, proj, inj, ext, rho);
(0 0 1 1)
> E := Extension(M,N,ext![0,0,1,1],rho);         
> IsIsomorphic(E, P);
true
> E := Extension(M,N,ext![0,0,2,2],rho);
> IsIsomorphic(E, P);
true
> E := Extension(M,N,ext![1,1,1,1],rho);
> IsIsomorphic(E, P);
false

*/
