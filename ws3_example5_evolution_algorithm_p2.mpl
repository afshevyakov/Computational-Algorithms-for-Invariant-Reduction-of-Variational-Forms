restart;
# Paper 27a: Algorithm 1 and Appendix B (ordinary Cartan forms).
# Evaluate one statement at a time; inspect each displayed check.
# If a required check is nonzero, stop manually and correct the input.
# HorizontalHomotopy here is the total horizontal homotopy of Appendix B;
# the affine quotient homotopy in Appendix C.2 is a separate construction.
with(DifferentialGeometry): with(JetCalculus):
# Checkpoints return residuals without stopping worksheet evaluation.
# This helper returns zero or the simplified nonzero coefficient residuals.
# It never interrupts execution automatically.
CheckZero:=proc(expr)
   local r;
   r:=evalDG(expr);
   if type(r, specfunc(anything, _DG)) then
      r:=map(simplify,DifferentialGeometry:-Tools:-DGinfo(r,"CoefficientSet"));
   else r:={simplify(r)}; end if;
   if andmap(z -> evalb(z=0),r) then return 0; end if;
   return r;
end proc:



# INPUT 1: number of dependent variables/evolution equations.
m:=1;
# INPUT 2: internal degree p (0 = conservation law, 1 = variational 1-form,
# 2 = variational 2-form).
p:=2;
# INPUT 3: jet order; choose it above every derivative order encountered.
K:=8;
# INPUT 4: ordered independent variables; the evolution variable is first.
independent_variables:=[t,x,y];



n:=nops(independent_variables):
dependent_variables:=seq(u||i, i=1..m):
odd_variables:=seq(q||i, i=1..m):



lhs_variables:=seq(F0||i, i=1..m), seq(F1||i, i=1..m):
psi_variables:=seq(pmo_psi||i, i=1..m), seq(p_psi||i, i=1..m):
mpo:=m+1:



DGsetup(independent_variables, [dependent_variables, odd_variables, 
lhs_variables, psi_variables], J, K):
Volume_form:=1:
for var in independent_variables do
   Volume_form:=evalDG(Volume_form &wedge D||var):
end do:



# INPUT 5: F0_form1, ..., F0_formm are the evolution left-hand sides u_t - f.
# Jet indices refer to the ordered independent_variables list above.
F0_form1:= u1[1] - u1[2]^2 - u1[2,2,2] - u1[2,2,3];



# The output must be zero before proceeding.
# CHECK 1 (expect 0): number of evolution equations.
`if`(assigned(F0_form||m) and not assigned(F0_form||mpo), 0, "WARNING: m does not match the number of equations");



for i from 1 to m do
   F1_form||i:=VerticalExteriorDerivative(F0_form||i):
end do:



# INPUT 6: both blocks of the LEFT cosymmetry (psi^p, psi^(p-1)).
# Replace odd q-variables by Cartan forms Cu, preserving their order.
# Specify every component, including zero components.
p_psi_form1:= 0;
pmo_psi_form1:= Cu1[2];



# The output must be zero before proceeding.
# CHECK 2 (expect 0): both left-cosymmetry blocks.
`if`(assigned(pmo_psi_form||m) and assigned(p_psi_form||m) and
   not assigned(pmo_psi_form||mpo) and not assigned(p_psi_form||mpo), 0, "WARNING: incorrect number of cosymmetry components");



# Step 1: reconstruct the conservation law from the left characteristic.
# The factor (-1)^p converts the tangent-system convention to Cartan forms.
# The homotopy path must lie in the coordinate domain (Appendix B remark).
psi_of_F:=
evalDG(expand(
   add(`if`(pmo_psi_form||i = 0, 0, 
   pmo_psi_form||i &wedge F1_form||i &wedge Volume_form), i=1..m) + 
   add(`if`(p_psi_form||i = 0, 0, 
   p_psi_form||i &wedge F0_form||i &wedge Volume_form), i=1..m)
)):
omega_hat:=(-1)^p*HorizontalHomotopy(psi_of_F):



# The output must be zero before proceeding.
# CHECK 3 (expect 0): reconstruct the conservation law.
CheckZero(HorizontalExteriorDerivative((-1)^p*omega_hat) - psi_of_F);



# INPUT 7: symmetry components phi01, ..., phi0m in internal coordinates.
# Eliminate all t-derivatives using the evolution system before entering them.
phi01:= x^2 - 2*x*y + 4*t^2*(u1[2]^2+u1[2,2,2]+u1[2,2,3]) + 4*t*(x-y)*u1[2];
# The output must be zero before proceeding.
# CHECK 4 (expect 0): number of symmetry components.
`if`(assigned(phi0||m) and not assigned(phi0||mpo), 0, "WARNING: m does not match the number of symmetry components");



E_phi:=
Prolong(
   add(evalDG(phi0||i*D_u||i[]), i=1..m),
K):
Lie_omega_hat:=
evalDG(
   Hook(E_phi, VerticalExteriorDerivative(omega_hat)) + 
   `if`(p=0, 0, VerticalExteriorDerivative(Hook(E_phi, omega_hat)))
):



E_q:=
Prolong(
   add(evalDG(q||i[]*D_u||i[]), i=1..m), 
K):
for i from 1 to m do
   phi1||i:=LieDerivative(E_q, phi0||i):
end do:
E_F:=
Prolong(
   add(evalDG(F0||i[]*D_u||i[] + F1||i[]*D_q||i[]), i=1..m), 
K):
# Right-cosymmetry lower block: (-1)^(p-1)*psi^(p-1), as in Algorithm 1.
lphi_F_psi_r:=add(LieDerivative(E_F, phi1||i)*(-1)^(p-1)*pmo_psi||i[], i=1..m) 
+ add(LieDerivative(E_F, phi0||i)*p_psi||i[], i=1..m):



# Step 2: integration by parts with independent auxiliary F and psi variables.
ForIntegrationByParts_coeff:=simplify(
   lphi_F_psi_r 
   - add(F0||i[]*EulerLagrange(lphi_F_psi_r)[2*m+i], i=1..m)
   - add(F1||i[]*EulerLagrange(lphi_F_psi_r)[3*m+i], i=1..m)
):
Replace_F_by_CF:=proc(expr)
   local res, j, i, var;
   res:= 0;
   for j from 0 to 1 do
      for i from 1 to m do
         for var in indets(expr, specindex(F||j||i)) do
            res:= res + diff(expr, var)*CF||j||i[op(var)];
         end do;
      end do;
   end do;
   return evalDG(res);
end proc:
ForIntegrationByParts_coeff_form:= Replace_F_by_CF(ForIntegrationByParts_coeff):
AF_CF:= HorizontalHomotopy(ForIntegrationByParts_coeff_form &wedge Volume_form):



# The output must be zero before proceeding.
# CHECK 5 (expect 0): integration by parts with Cartan forms.
CheckZero(ForIntegrationByParts_coeff_form &wedge Volume_form 
- HorizontalExteriorDerivative(AF_CF));



Replace_CF_by_F_field:=
Prolong(
   add(evalDG(F0||i[]*D_F0||i[] + F1||i[]*D_F1||i[]), i=1..m), 
K):
AF_incomplete:= evalDG(-Hook(Replace_CF_by_F_field, AF_CF)):



# The output must be zero before proceeding.
# CHECK 6 (expect 0): restore the auxiliary F variables.
CheckZero(ForIntegrationByParts_coeff &wedge Volume_form 
- HorizontalExteriorDerivative(AF_incomplete));



Replace_q_by_Cu_F_by_F_form_psi_by_psi_form:=proc(expr)
   local res, i_F, i_q, i_psi, var_q, var_F0, var_F1, var_pmo_psi, var_p_psi;
   res:= 0;
   for i_F from 1 to m do
      for i_psi from 1 to m do
         for var_F0 in indets(expr, specindex(F0||i_F)) do
            for var_p_psi in indets(expr, specindex(p_psi||i_psi)) do
               if diff(expr, var_F0, var_p_psi) <> 0 and 
               p_psi_form||i_psi <> 0 then
                  res:= res + diff(expr, var_F0, var_p_psi) 
                  *TotalDiff(F0||_form||i_F, [op(var_F0)]) 
                  &wedge TotalDiff(p_psi_form||i_psi, [op(var_p_psi)]);
               end if;
            end do;
         end do;
         for var_F1 in indets(expr, specindex(F1||i_F)) do
            for var_pmo_psi in indets(expr, specindex(pmo_psi||i_psi)) do
               if diff(expr, var_F1, var_pmo_psi) <> 0 and 
               pmo_psi_form||i_psi <> 0 then
                  res:= res + diff(expr, var_F1, var_pmo_psi) 
                  *TotalDiff(F1||_form||i_F, [op(var_F1)]) 
                  &wedge TotalDiff(pmo_psi_form||i_psi, [op(var_pmo_psi)]);
               end if;
            end do;
         end do;
         for i_q from 1 to m do
            for var_F0 in indets(expr, specindex(F0||i_F)) do
               for var_q in indets(expr, specindex(q||i_q)) do
                  for var_pmo_psi in indets(expr, specindex(pmo_psi||i_psi)) do
                     if diff(expr, var_F0, var_q, var_pmo_psi) <> 0 and 
                     pmo_psi_form||i_psi <> 0 then
                        res:= res + diff(expr, var_F0, var_q, var_pmo_psi) 
                        *TotalDiff(F0||_form||i_F, [op(var_F0)])
                        &wedge Cu||i_q[op(var_q)] 
                        &wedge TotalDiff(pmo_psi_form||i_psi,[op(var_pmo_psi)]);
                     end if;
                  end do;
               end do;
            end do;
         end do;
      end do;
   end do;
   return evalDG(res);
end proc:



AF:= add(
   Replace_q_by_Cu_F_by_F_form_psi_by_psi_form(op([1,2,i,2], AF_incomplete)) 
   &wedge _DG([["biform",J,[n-1, 0]],[[op([1,2,i,1],AF_incomplete),1]]]), 
   i=1..nops(op([1,2], AF_incomplete))
):



# Step 0: this closedness identity checks invariance, after reconstruction.
# The output must be zero before proceeding to the final homotopy.
# CHECK 7 (expect 0): invariance before the final homotopy.
CheckZero(HorizontalExteriorDerivative(Lie_omega_hat - AF));
# Step 3: compute the potential; its restriction to E_X gives the reduction.
vartheta_hat:=HorizontalHomotopy(Lie_omega_hat - AF);



# The output must be zero before proceeding.
# CHECK 8 (expect 0): reconstruct the final potential.
CheckZero(HorizontalExteriorDerivative(vartheta_hat) - (Lie_omega_hat - AF));


