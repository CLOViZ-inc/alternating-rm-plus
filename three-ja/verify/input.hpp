// Each data row has an immutable multi-index and an exact number of columns.
#include <cassert>
#include <cmath>
#include <iostream>
#include <fstream>
#include <sstream>
#include <string>
#include <cerrno>
#include <cstdlib>
struct Row{
 std::istringstream stream;
 Row(std::istream &f){std::string s;assert(bool(std::getline(f,s)));stream.str(s);}
 void key(int v){std::string s;assert((stream>>s)&&s==std::to_string(v));}
 double number(){
   std::string s;assert((stream>>s)&&s.find('\0')==std::string::npos);
   assert((s.rfind("0x",0)==0||s.rfind("-0x",0)==0)&&s.find('p')!=std::string::npos);
   errno=0;char *e;double x=std::strtod(s.c_str(),&e);
   assert(errno==0&&e==s.c_str()+s.size()&&std::isfinite(x));return x;
 }
 void end(){stream>>std::ws;assert(stream.eof()&&!stream.bad());}
};
void done(std::istream& f){assert(f.peek()==EOF&&f.eof()&&!f.bad());}
