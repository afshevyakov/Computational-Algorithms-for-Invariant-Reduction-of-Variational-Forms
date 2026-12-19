restart;
# WS2: verification of Examples 1-4 (Section 3) and Section 8.2 for
# u_t = u_x^2 + u_xxx + u_xxy, eq. (3.3).
# v1 = auxiliary (symbolic) characteristic chi; Cartan forms Cu1[..] = theta_alpha
# represent the odd variables q_alpha (Section 3.2, Appendix A).
# All CHECKs must print 0 (6 checkpoints).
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
# INPUTS: the running equation of Examples 1-4; v1 is a free test characteristic.
# K = 8 covers the derivatives generated below. Change the corresponding printed
# representatives and targets as well if the equation or cosymmetry is changed.
m := 1:  K := 8:
DGsetup([t, x, y], [u1, v1], J, K):
Vol := evalDG(Dt &wedge Dx &wedge Dy):
F_form1 := u1[1] - u1[2]^2 - u1[2,2,2] - u1[2,2,3];
f1 := expand(u1[1] - F_form1):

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

# Adjoint linearization of F applied to psi (off-shell).
AdjLinF := proc(psi)
      local res, var, alpha;
   res := 0;
   for var in indets(F_form1, specindex(u1)) do
      alpha := [op(var)];
      if nops(alpha) = 0 then res := res + diff(F_form1, var)*psi;
      else res := res + (-1)^nops(alpha)*TotalDiff(diff(F_form1, var)*psi, alpha);
      end if;
   end do;
   return expand(res);
end proc:

# INPUT: the ambient cosymmetry representative (3.5).
psi1 := 3*t*u1[1,2] + x*u1[2,2] + y*u1[2,3] + 2*u1[2];
# CHECK 1 (expect 0): l*_F(psi) vanishes on E.
# The output must be zero before proceeding.
CheckZero(OnShell( AdjLinF(psi1) ));

# DERIVED VERIFICATION: the formulas below reproduce the manuscript.
# omega'_psi from Example 2, with q -> Cartan forms.
psi1x  := TotalDiff(psi1, [2]):  psi1xx := TotalDiff(psi1, [2,2]):
omega1 := evalDG(  psi1  * Cu1[]    &wedge Dx &wedge Dy
   - psi1xx* Cu1[]    &wedge Dt &wedge Dx
   + (2*u1[2]*psi1 + psi1xx) * Cu1[] &wedge Dt &wedge Dy
   + psi1  * Cu1[2,2] &wedge Dt &wedge Dy
   - psi1x * Cu1[2]   &wedge Dt &wedge Dy
   + psi1  * Cu1[2,3] &wedge Dt &wedge Dy
   - psi1x * Cu1[3]   &wedge Dt &wedge Dy ):

# CHECK 2 (expect 0): the off-shell identity (3.1) with chi = q, i.e.
# The output must be zero before proceeding.
#   d_0(omega'_psi) = psi l_F(q) - l*_F(psi) q  (eq. (3.7) and Section 3.2).
# With q written as the Cartan form theta the right-hand side acquires the
# factor (-1)^p = -1 (p = 1), see Section 4 and Appendix A; hence sgn = 1 below.
sgn := 1:
dvF := VerticalExteriorDerivative(F_form1):
# The output must be zero before proceeding.
CheckZero(evalDG( HorizontalExteriorDerivative(omega1)
   + sgn*( psi1*(dvF &wedge Vol) - AdjLinF(psi1)*(Cu1[] &wedge Vol) ) ));

# Example 3, eq. (3.8): CHECK 3 (expect three zeros): l*_E o Dx - (Dx)* o l_E = 0 on E, i.e.
# l*_F(Dx chi) + Dx(l_F(chi)) vanishes on E for symbolic chi = v1.
E_v := Prolong( evalDG(v1[]*D_u1[]), K ):
lFv := LieDerivative(E_v, F_form1):
# The output must be zero before proceeding.
CheckZero(OnShell( AdjLinF(TotalDiff(v1[], [2])) + TotalDiff(lFv, [2]) ));

# The printed representative (3.11), also (3.16) with odd jets written as
# Cartan forms, is d_v-closed. Its characteristic identity requires the
# correction vanishing on E described in (3.15).
omega_nabla := evalDG(
   1/2*Cu1[2] &wedge Cu1[] &wedge Dx &wedge Dy
   -1/2*Cu1[2,2,2] &wedge Cu1[] &wedge Dt &wedge Dx
   +1/2*(2*u1[2]*Cu1[2] &wedge Cu1[]
      +Cu1[2] &wedge Cu1[2,2]-Cu1[2,2] &wedge Cu1[2]
      +Cu1[2,2,2] &wedge Cu1[]+Cu1[2] &wedge Cu1[2,3]
      -Cu1[2,2] &wedge Cu1[3]) &wedge Dt &wedge Dy):
omega_char := evalDG(omega_nabla-1/2*Cu1[] &wedge dvF &wedge Dt &wedge Dy):
# Both outputs must be zero before proceeding.
CheckZero(evalDG(HorizontalExteriorDerivative(omega_char)
   -Cu1[2] &wedge dvF &wedge Vol));
CheckZero(VerticalExteriorDerivative(omega_nabla));

# Example 4, eq. (3.17) and Remark 6: nabla_e*(F) = E(L) for nabla_e = D_x, i.e.
# CHECK 4 (expect 0): E(lambda) + D_x(F) = 0 (Section 8.2).
# The output must be zero before proceeding.
lambda := (u1[1]*u1[2] + u1[2,2]*(u1[2,2] + u1[2,3]))/2 - u1[2]^3/3:
EL := EulerLagrange(lambda):
# The output must be zero before proceeding.
CheckZero(simplify( EL[1] + TotalDiff(F_form1, [2]) ));

# Scaling symmetry -3t dt - x dx - y dy + u du (Example 4, Section 8.2):
# characteristic phi_s = u + 3t u_t + x u_x + y u_y on the ambient jet space.
phis_ambient := u1[] + 3*t*u1[1] + x*u1[2] + y*u1[3]:
phis := OnShell(phis_ambient):     # the same characteristic in internal coordinates
# CHECK 5 (expect 0): phi_s is a symmetry.
# The output must be zero before proceeding.
E_phis := Prolong( evalDG(phis*D_u1[]), K ):
# The output must be zero before proceeding.
CheckZero(OnShell( LieDerivative(E_phis, F_form1) ));

# CHECK 6 (expect 0): the cosymmetry (3.5) originates from the scaling, eq. (8.3):
# The output must be zero before proceeding.
# D_x(phi_s) = psi identically on the ambient jet space (no restriction to E).
# The output must be zero before proceeding.
CheckZero(expand( TotalDiff(phis_ambient, [2]) - psi1 ));

