restart;
# WS4: Example 6, Section 8.4 -- reduction of the (v_x, w_x) conservation law
# of the cotangent covering of Pavlov's equation under the higher symmetry
# (5.15) (p = 0). Evolution form (5.16): u1 = v, u2 = v_t, u3 = w, u4 = w_t.
# Notation: F_form_i = F^i (F0_form_i in Appendix B), psi_i = psi^p_i,
# phi0_i = phi^i in internal coordinates. All CHECKs must print 0 (8 checkpoints).
# Inputs: m=4, K=8, independent_variables=[t,x,y], F_form1..4,
# psi1..4 and phi01..04 below. The polynomial data use the entire jet space,
# as in RemDomain; the scalar homotopy path stays in that domain.
# Stop manually if any checkpoint is not zero; correct it before proceeding.
with(DifferentialGeometry): with(JetCalculus):
# Checkpoints return residuals without stopping worksheet evaluation.
# The output must be zero before proceeding.
CheckZero:=proc(expr)
   local r;
   r:=evalDG(expr);
   if type(r, specfunc(anything, _DG)) then
      r:=map(simplify,DifferentialGeometry:-Tools:-DGinfo(r,"CoefficientSet"));
   else r:={simplify(r)}; end if;
   if andmap(z -> evalb(z=0),r) then return 0; end if;
   return r;
end proc:

m := 4;  K := 8;
independent_variables := [t, x, y];

F_form1 := u1[1] - u2[];
F_form2 := u2[1] - u1[2,3] - u2[]*u1[2,2] + u1[2]*u2[2];
F_form3 := u3[1] - u4[];
F_form4 := u4[1] - u3[2,3] - u2[]*u3[2,2] + u1[2]*u4[2] - 2*(u2[2]*u3[2] - u1[2,2]*u4[]);

# Multiplier psi^p = (-u4_x, u3_x, -u2_x, u1_x), Example 6.
psi1 := -u4[2]:  psi2 := u3[2]:  psi3 := -u2[2]:  psi4 := u1[2]:

n := nops(independent_variables):  mpo := m + 1:
dependent_variables := seq(u||i,  i = 1..m):
aux_variables       := seq(FF||i, i = 1..m):
DGsetup(independent_variables, [dependent_variables, aux_variables], J, K):
Volume_form := 1:
for var in independent_variables do
   Volume_form := evalDG(Volume_form &wedge D||var):
end do:
for i from 1 to m do f||i := expand(u||i[1] - F_form||i): end do:

# OnShell: eliminate t-derivatives of u via F = 0 and consequences.
OnShell := proc(expr)
      local res, oldres, i, var, idx, pos, idx_red;
   res := expand(expr);
   do
      oldres := res;
      for i from 1 to m do
         for var in indets(res, specindex(u||i)) do
            idx := [op(var)];
            if member(1, idx, 'pos') then
               idx_red := subsop(pos = NULL, idx);
               if nops(idx_red) = 0 then res := subs(var = f||i, res);
               else res := subs(var = TotalDiff(f||i, idx_red), res); end if;
            end if;
         end do;
      end do;
      res := expand(res);
      if res = oldres then break; end if;
   end do;
   return simplify(res);
end proc:

# AdjointStar(j): j-th component of l*_phi(psi), from the defining formula
#   sum_alpha (-1)^|alpha| D_alpha( (d phi^i/d u^j_alpha) psi_i )   (off-shell); cf. Remark 11.
AdjointStar := proc(j)
      local res, i, var, alpha, g;
   res := 0;
   for i from 1 to m do
      for var in indets(phi0||i, specindex(u||j)) do
         alpha := [op(var)];
         g := diff(phi0||i, var) * psi||i;
         if nops(alpha) = 0 then res := res + g;
         else res := res + (-1)^nops(alpha) * TotalDiff(g, alpha); end if;
      end do;
   end do;
   return expand(res);
end proc:

# Higher symmetry (5.15): phi^1 = phi^2 = 0, phi^3 as in Example 6, phi^4 = D_t(phi^3)|_E
# (on-shell elimination of t-derivatives).
phi01 := 0:  phi02 := 0:
phi03 := u1[2,2,3] + u1[2,2,2]*(u2[] + u1[2]^2)
   + u1[2,2]*(u2[2] + u1[2]*u1[2,2]) + u1[2]*u2[2,2]:
phi04 := OnShell( TotalDiff(phi03, [1]) ):

# CHECK 1 (expect m zeros): Euler operators annihilate psi_i F^i (psi is a multiplier).
# The output must be zero before proceeding.
EL_multiplier := EulerLagrange( add(psi||i * F_form||i, i = 1..m) ):
# The output must be zero before proceeding.
seq(CheckZero(simplify(EL_multiplier[j])), j = 1..m);

# d_h(omega_hat) = psi_i F^i vol, i.e. eq. (5.3) at p = 0; omega_hat of Example 6.
CL_divergence := evalDG( add(psi||i * F_form||i, i = 1..m) &wedge Volume_form ):
# Use the representative printed in Example 6; CHECK 2 verifies its identity.
omega_hat := evalDG(-u1[2]*u3[2]*Dt &wedge Dx
 +(u1[1]*u4[]-u2[1]*u3[]-u2[]*u4[]
   +u1[2]*u2[]*u3[2]-u1[2]^2*u4[])*Dt &wedge Dy
 +(u1[2]*u4[]-u2[2]*u3[])*Dx &wedge Dy);

# CHECK 2 (expect 0).
# The output must be zero before proceeding.
CheckZero(evalDG( HorizontalExteriorDerivative(omega_hat) - CL_divergence ));

# Algorithm 1, Step 0 (invariance check), eq. (5.8) at p = 0.
# CHECK 3 (expect m zeros): E_phi(psi) + l*_phi(psi) = 0 on E.
# The output must be zero before proceeding.
E_phi := Prolong( add(evalDG(phi0||i * D_u||i[]), i = 1..m), K ):
# The output must be zero before proceeding.
seq(CheckZero( OnShell( LieDerivative(E_phi, psi||j) + AdjointStar(j) )), j = 1..m );

# Bilinear expression, with F represented by auxiliary variables FF.
E_FF := Prolong( add(evalDG(FF||i[] * D_u||i[]), i = 1..m), K ):
IBP_expr := expand(
   add( LieDerivative(E_FF, phi0||j) * psi||j, j = 1..m )
   - add( FF||j[] * AdjointStar(j), j = 1..m ) ):

# CHECK 4 (expect 2m zeros): a total divergence has vanishing Euler derivatives.
# The output must be zero before proceeding.
EL_ibp := EulerLagrange(IBP_expr):
# The output must be zero before proceeding.
seq(CheckZero(simplify(EL_ibp[j])), j = 1..2*m);

# FF-jets -> Cartan forms; integrate by parts via horizontal homotopy.
Replace_FF_by_CFF := proc(expr)
      local res, i, var;
   res := 0;
   for i from 1 to m do
      for var in indets(expr, specindex(FF||i)) do
         res := res + diff(expr, var) * CFF||i[op(var)];
      end do;
   end do;
   return evalDG(res);
end proc:
IBP_form := Replace_FF_by_CFF(IBP_expr):
AF_CF := HorizontalHomotopy( evalDG(IBP_form &wedge Volume_form) ):
# CHECK 5 (expect 0).
# The output must be zero before proceeding.
CheckZero(evalDG( IBP_form &wedge Volume_form - HorizontalExteriorDerivative(AF_CF) ));

# Restore FF from Cartan forms.
Restore_field := Prolong( add(evalDG(FF||i[] * D_FF||i[]), i = 1..m), K ):
AF_aux := evalDG( -Hook(Restore_field, AF_CF) ):
# CHECK 6 (expect 0).
# The output must be zero before proceeding.
CheckZero(evalDG( IBP_expr &wedge Volume_form - HorizontalExteriorDerivative(AF_aux) ));

# Substitute the actual F^i (coefficient-wise; internal degree 0).
SubsFF := proc(g)
      local res, i, var, idx;
   res := g;
   for i from 1 to m do
      for var in indets(res, specindex(FF||i)) do
         idx := [op(var)];
         if nops(idx) = 0 then res := subs(var = F_form||i, res);
         else res := subs(var = TotalDiff(F_form||i, idx), res); end if;
      end do;
   end do;
   return expand(res);
end proc:
AF := DifferentialGeometry:-Tools:-DGmap(1, SubsFF, AF_aux):

# L_{E_phi} omega_hat - A F = d_h vartheta_hat.
Lie_omega_hat := evalDG( Hook(E_phi, VerticalExteriorDerivative(omega_hat)) ):
alpha := evalDG(Lie_omega_hat - AF):

# Polynomial data permit the vertical radial homotopy in Step 3 to be
# evaluated exactly by homogeneous degree, without a symbolic scalar integral.
# ZeroSection substitutes zero for every dependent jet; t,x,y stay fixed.
ZeroSection := proc(expr)
   local jetvars, z, i;
   jetvars := {seq(op(indets(expr, specindex(u||i))), i=1..m)};
   return subs({seq(z=0, z in jetvars)}, expr);
end proc:
# CHECK 7 (two zeros): alpha is d_h-closed and has zero restriction to the
# zero section. Both are required by the polynomial homotopy below.
# Stop manually if either residual is not zero; correct it before proceeding.
CheckZero(HorizontalExteriorDerivative(alpha));
CheckZero(DifferentialGeometry:-Tools:-DGmap(1, ZeroSection, alpha));

# Set beta=H_h(d_v alpha), so d_h beta=d_v alpha. With radial field R,
# H_v beta = integral_0^1 h_s^*(i_R beta) ds/s and d_h H_v=-H_v d_h.
# Therefore vartheta_hat=-H_v beta satisfies d_h vartheta_hat=alpha.
# The straight radial path is contained in the entire polynomial jet domain.
beta := HorizontalHomotopy(VerticalExteriorDerivative(alpha)):
# CHECK 8, part a: verify the positive-vertical-degree homotopy identity.
# Stop manually if the residual is not zero; correct it before proceeding.
CheckZero(HorizontalExteriorDerivative(beta)-VerticalExteriorDerivative(alpha));
Radial_field := Prolong(add(evalDG(u||i[]*D_u||i[]), i=1..m), K):
radial_contraction := evalDG(-Hook(Radial_field, beta)):
# CHECK 8, part b: the contraction must have no degree-zero term.
# Stop manually if the residual is not zero; correct it before proceeding.
CheckZero(DifferentialGeometry:-Tools:-DGmap(1, ZeroSection, radial_contraction));
PolynomialRadialIntegral := proc(expr)
   local jetvars, z, scaled, homotopy_scale, d, k, i;
   jetvars := {seq(op(indets(expr, specindex(u||i))), i=1..m)};
   scaled := expand(subs({seq(z=homotopy_scale*z, z in jetvars)}, expr));
   if scaled=0 then return 0; end if;
   d := degree(scaled, homotopy_scale);
   # Hook has already contributed one jet factor. A degree-k term therefore
   # integrates as integral_0^1 s^(k-1) ds = 1/k.
   return expand(add(coeff(scaled, homotopy_scale, k)/k, k=1..d));
end proc:
vartheta_hat := DifferentialGeometry:-Tools:-DGmap(1,
   PolynomialRadialIntegral, radial_contraction);
# CHECK 8, part c: verify the full, off-shell Step 3 identity.
# Stop manually if the residual is not zero; correct it before proceeding.
CheckZero(HorizontalExteriorDerivative(vartheta_hat)-alpha);

# Optional native scalar recomputation, which can take substantially longer:
# vartheta_hat_native := HorizontalHomotopy(alpha);
# CheckZero(HorizontalExteriorDerivative(vartheta_hat_native)-alpha);
# The active computation above constructs the primitive from alpha only;
# it does not substitute the printed answer or use the scaling-symmetry shortcut.

# n = 3: the reduction is a horizontal 1-form (mod d_0-exact terms).
vartheta_on_E := DifferentialGeometry:-Tools:-DGmap(1, OnShell, vartheta_hat);
# Compare with vartheta of Example 6 (v = u1, v_t = u2, ...); representatives
# may differ by a d_0-exact form (see the footnote in Section 8.4). Its restrictions
# to E_X and to the reduced Pavlov system V represent the reduced conservation law
# (Remarks 14, 15).

