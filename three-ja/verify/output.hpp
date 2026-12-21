using Five=array<P,5>;
Vec value(const Path&z,P t,int k=0){
 Vec a{};for(int i=N;i>=k;i--)for(int j=0;j<6;j++)a[j]=t*a[j]+double(bin(i,k))*z[i][j];
 return a;
}
void report(const char*key,const P&x){
 printf("%s [%.9g %.9g] rad %.6g\n",key,x.low(),x.high(),x.r);
}
void finish(const Path&z,double e){
 P T(.089);
 for(int j=0;j<4;j++)T=(T+value(z,T)[3]*inv(-value(z,T,1)[3])).strip();
 auto a=value(z,T);report("tau",T);report("resY",a[3]);
 auto f=rangeT(z,B(.089,.016),1);
 printf("y' %.9g %.9g\n",f[3].lo(),f[3].hi());
 assert((T-.089).mag()<.006&&f[3].hi()<-.044);
 assert(f[0].mag()<.0014&&f[1].mag()<.0057&&f[2].mag()<.0007&&f[4].mag()<.073&&f[5].mag()<.0007);
 auto box=rangeT(z,B(.089,.016));
 assert(box[0].lo()>.042&&box[0].hi()<.049&&box[1].mag()<.035&&box[4].mag()<.0026);
 assert((box[2]-1).mag()<.004&&(box[5]-1).mag()<.001);
 double d=up((a[3].mag()+e)/(-f[3].hi()-1.e-7));assert(d<1.e-6);
 P x=a[0]+err(up(e+d*f[0].mag())),u=a[1]+err(up(e+d*f[1].mag())),A=a[2]+err(up(e+d*f[2].mag()));
 P v=a[4]+err(up(e+d*f[4].mag())),E=a[5]+err(up(e+d*f[5].mag()));
 P U=x*x+u*u,V=v*v;
 P R=root(A*A+ic*U),S=root(E*E+jc*V);
 P L=par_c*R+(1-par_c)*S;
 P J=(U*inv(R+A)+V*inv(S+E))*inv(L);
 P dc=par_c*(1-par_c)*(R-S)*inv(L);
 P uu=u*inv(root(R*L)),vv=v*inv(root(S*L)),hr=inv(root(R*S));
 P dj=J-.5*par_r*par_r;
 P da=2*dj*inv(.0027*(root(par_r*par_r+2*dj)+par_r));
 P db=dc*inv(P(.00098));
 P z0=uu+.031998186495+.00153769*(var(0,0,1)+da);
 P z1=vv+.0114*h*hr;
 report("dj",dj);report("da",da);report("db",db);report("z0",z0);report("z1",z1);report("hr",hr);
 assert(da.mag()<.0003&&db.mag()<.00012);
 FILE*fout=fopen("oracle.dat","w");assert(fout);
 for(int i=0;i<Size;i++){
   for(int j=0;j<5;j++)fprintf(fout,"%d ",(id[i]>>(3*j))&7);
   for(auto*p:{&da,&db,&z0,&z1,&hr})fprintf(fout,"%a ",p->a[i]);
   fprintf(fout,"\n");
 }
 for(auto*p:{&da,&db,&z0,&z1,&hr})fprintf(fout,"%a ",p->r);
 fprintf(fout,"\n");assert(!ferror(fout)&&fclose(fout)==0);
}
