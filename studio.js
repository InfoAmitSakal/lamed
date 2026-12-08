"use strict";

const byId = id => document.getElementById(id);
const canvas = byId("scene");
const controls = [...document.querySelectorAll("input[type=range]")];
const materials = [...document.querySelectorAll("[data-material]")];
const backgrounds = [...document.querySelectorAll("[data-background]")];
const palette = [...document.querySelectorAll("[data-color]")];
const colorControl = byId("glyph-color");
const stage = document.querySelector(".stage");
const backdrop = new Image();
backdrop.src = "meadow.webp";
const backgroundsForExport = {landscape:"#4e7d69",paper:"#fdfdfc",gray:"#b8bcb8",ink:"#242624"};
const colorChannels = hex => [1,3,5].map(start => parseInt(hex.slice(start,start+2),16)/255);
const start = {yaw:0,pitch:0,zoom:1,spin:false,material:0,background:"landscape",color:colorControl.defaultValue};
const state = {...start};
const radians = angle => angle * Math.PI / 180;
const clamp = (value,min,max) => Math.min(max,Math.max(min,value));

function outlinePoints(path) {
  const points = [];
  let x = 0;
  let y = 0;
  for (const [, type, data] of path.matchAll(/([MvhlcZ])([^MvhlcZ]*)/g)) {
    const values = (data.match(/-?\d*\.?\d+/g) || []).map(Number);
    const size = {M:2,h:1,v:1,l:2,c:6,Z:0}[type];
    if (size === 0) continue;
    // Illustrator can pack several consecutive segments behind one command letter.
    for (let index=0;index<values.length;index+=size) {
      if (type === "M") [x,y] = values.slice(index,index+2);
      if (type === "l") {x += values[index]; y += values[index+1];}
      if (type === "h") x += values[index];
      if (type === "v") y += values[index];
      if (type === "c") {
        const [ax,ay,bx,by,dx,dy] = values.slice(index,index+6);
        const length = Math.hypot(ax,ay)+Math.hypot(bx-ax,by-ay)+Math.hypot(dx-bx,dy-by);
        const steps = Math.max(3,Math.ceil(length/4));
        for (let i=1;i<steps;i++) {
          const t=i/steps;
          const s=1-t;
          points.push([x+3*s*s*t*ax+3*s*t*t*bx+t*t*t*dx,y+3*s*s*t*ay+3*s*t*t*by+t*t*t*dy]);
        }
        x += dx;
        y += dy;
      }
      points.push([x,y]);
    }
  }
  if (Math.hypot(points.at(-1)[0]-points[0][0],points.at(-1)[1]-points[0][1]) < .01) points.pop();
  const polygon = points.map(([px,py]) => [(px-540)/354,(675-py)/354]);
  const signedArea = polygon.reduce((sum,[px,py],i) => {
    const [qx,qy] = polygon[(i+1)%polygon.length];
    return sum+px*qy-py*qx;
  },0);
  return signedArea > 0 ? polygon : polygon.reverse();
}

const cross = (a,b,c) => (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);

function triangulate(polygon) {
  const remaining = polygon.map((_,i) => i);
  const faces = [];
  while (remaining.length > 3) {
    const ear = remaining.findIndex((i,k) => {
      const j = remaining[(k+remaining.length-1)%remaining.length];
      const l = remaining[(k+1)%remaining.length];
      const a = polygon[j], b = polygon[i], c = polygon[l];
      if (cross(a,b,c) <= 1e-10) return false;
      return !remaining.some(n => {
        if (n === i || n === j || n === l) return false;
        const point = polygon[n];
        return cross(a,b,point) >= -1e-10 && cross(b,c,point) >= -1e-10 && cross(c,a,point) >= -1e-10;
      });
    });
    if (ear < 0) throw new Error("Could not triangulate the glyph");
    faces.push(remaining[(ear+remaining.length-1)%remaining.length],remaining[ear],remaining[(ear+1)%remaining.length]);
    remaining.splice(ear,1);
  }
  return faces.concat(remaining);
}

function createMesh(polygon) {
  const next = i => (i+1)%polygon.length;
  const edges = polygon.map(([x,y],i) => {
    const [xx,yy] = polygon[next(i)];
    const length = Math.hypot(xx-x,yy-y);
    return [(yy-y)/length,(x-xx)/length];
  });
  const corners = edges.map((out,i) => {
    const before = edges[(i+edges.length-1)%edges.length];
    const denominator = Math.max(.45,1+out[0]*before[0]+out[1]*before[1]);
    return [(out[0]+before[0])/denominator,(out[1]+before[1])/denominator];
  });
  const bevel = .014;
  const inset = polygon.map(([x,y],i) => [x-bevel*corners[i][0],y-bevel*corners[i][1]]);
  const mesh = [];
  // Position includes a depth coefficient. The final component is the bevel's fixed z offset.
  function vertex(i,insetSize,side,offset,normal) {
    const [x,y] = polygon[i], [nx,ny] = corners[i];
    mesh.push(x-insetSize*nx,y-insetSize*ny,side,normal[0],normal[1],normal[2],offset);
  }
  const face = triangulate(inset);
  for (const side of [1,-1]) {
    for (const i of face) vertex(i,bevel,side,0,[0,0,side]);
  }
  for (let i=0;i<polygon.length;i++) {
    const j = next(i);
    const [ex,ey] = edges[i];
    function sideNormal(k) {
      const [nx,ny] = corners[k];
      const length = Math.hypot(nx,ny);
      if (length < .001 || (nx*ex+ny*ey)/length < .95) return [ex,ey];
      return [nx/length,ny/length];
    }
    function ring(k, side, angle) {
      const [nx,ny] = sideNormal(k);
      const s = Math.sin(angle), c = Math.cos(angle);
      vertex(k,bevel*(1-s),side,-side*bevel*(1-c),[nx*s,ny*s,side*c]);
    }
    const end = Math.PI/2;
    ring(i,1,end); ring(j,1,end); ring(j,-1,end);
    ring(i,1,end); ring(j,-1,end); ring(i,-1,end);
    for (const side of [1,-1]) {
      for (let step=0;step<5;step++) {
        const a = end*step/5, b = end*(step+1)/5;
        ring(i,side,a); ring(j,side,a); ring(j,side,b);
        ring(i,side,a); ring(j,side,b); ring(i,side,b);
      }
    }
  }
  return new Float32Array(mesh);
}

const vertexSource = `
attribute vec3 shape;
attribute vec3 normal;
attribute float offsetZ;
uniform vec3 scale;
uniform vec2 rotation;
uniform vec2 framing;
varying vec3 world;
varying vec3 surface;
varying vec3 local;
varying float bevelAmount;
vec3 rotate(vec3 p) {
  float cy=cos(rotation.x), sy=sin(rotation.x);
  float cx=cos(rotation.y), sx=sin(rotation.y);
  p=vec3(cy*p.x+sy*p.z,p.y,-sy*p.x+cy*p.z);
  return vec3(p.x,cx*p.y-sx*p.z,sx*p.y+cx*p.z);
}
void main(){
  local=vec3(shape.xy,shape.z*scale.z+offsetZ);
  world=rotate(vec3(shape.xy*scale.xy,local.z));
  surface=rotate(vec3(normal.xy/scale.xy,normal.z));
  bevelAmount=1.0-abs(normal.z);
  gl_Position=vec4(world.xy*framing,-world.z*0.25,1.0);
}
`;

const fragmentSource = `
precision mediump float;
uniform vec3 direction;
uniform float intensity;
uniform float gloss;
uniform float grain;
uniform float material;
uniform vec3 pigment;
varying vec3 world;
varying vec3 surface;
varying vec3 local;
varying float bevelAmount;
float softbox(float position, float halfWidth, float edge) {
  return 1.0-smoothstep(halfWidth,halfWidth+edge,abs(position));
}
void main(){
  vec3 n=normalize(surface);
  vec3 eye=normalize(vec3(0.0,0.0,5.8)-world);
  vec3 studioNormal=normalize(n+vec3(local.x*0.20,local.y*0.12,0.0)*abs(n.z));
  vec3 reflected=reflect(-eye,studioNormal);
  vec3 halfVector=normalize(direction+eye);
  float facing=max(dot(n,direction),0.0);
  float highlight=pow(max(dot(studioNormal,halfVector),0.0),mix(6.0,58.0,gloss));
  float rim=pow(1.0-max(dot(n,eye),0.0),3.1);
  float strip=softbox(reflected.x+reflected.y*0.24-0.57,0.047,0.105)
      * softbox(reflected.y-0.16,0.45,0.18);
  float fill=softbox(reflected.y+0.63,0.07,0.19)*0.34;
  float key=pow(max(dot(reflected,direction),0.0),mix(8.0,31.0,gloss));
  float base=0.012+0.026*facing*intensity;
  float edge=pow(max(dot(n,vec3(0.62,0.32,0.717)),0.0),16.0)*smoothstep(0.04,0.28,bevelAmount);
  float reflection=(strip*0.28+fill)*gloss+intensity*(highlight*0.24+key*0.28+edge*gloss*0.95);
  float value=base+reflection+rim*(0.025+gloss*0.17);
  if(material>0.5 && material<1.5){
    value=0.038+facing*intensity*0.32+reflection*mix(0.22,0.52,gloss)+rim*0.06;
  } else if(material>1.5){
    value=0.09+facing*intensity*0.12+reflection*1.17+strip*0.55+fill*0.48+rim*0.27;
  }
  float hash=fract(52.9829189*fract(dot(mod(gl_FragCoord.xy,vec2(237.0)),vec2(0.06711056,0.00583715))));
  value+=(hash-0.5)*grain*(0.048+0.31*clamp(value,0.0,0.68));
  value=clamp(value,0.0,1.0);
  float light=clamp(0.42+0.53*facing*intensity+0.23*value-0.15*rim,0.17,1.04);
  float specular=clamp(value*mix(0.42,0.76,gloss),0.0,0.83);
  if(material>1.5) specular=clamp(specular*1.45+0.09,0.0,0.9);
  float texture=(hash-0.5)*grain*0.12;
  gl_FragColor=vec4(clamp(mix(pigment*light,vec3(1.0),specular)+texture,0.0,1.0),1.0);
}
`;

function makeRenderer() {
  const gl = canvas.getContext("webgl",{alpha:true,antialias:true});
  if (!gl) return makeSoftwareRenderer();
  const program = gl.createProgram();
  function compile(type,source) {
    const shader = gl.createShader(type);
    gl.shaderSource(shader,source);
    gl.compileShader(shader);
    if (!gl.getShaderParameter(shader,gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(shader));
    gl.attachShader(program,shader);
    gl.deleteShader(shader);
  }
  compile(gl.VERTEX_SHADER,vertexSource);
  compile(gl.FRAGMENT_SHADER,fragmentSource);
  gl.linkProgram(program);
  if (!gl.getProgramParameter(program,gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(program));
  gl.useProgram(program);
  const mesh = createMesh(outlinePoints(byId("outline").getAttribute("d")));
  const buffer = gl.createBuffer();
  gl.bindBuffer(gl.ARRAY_BUFFER,buffer);
  gl.bufferData(gl.ARRAY_BUFFER,mesh,gl.STATIC_DRAW);
  for (const [name,size,offset] of [["shape",3,0],["normal",3,12],["offsetZ",1,24]]) {
    const attribute = gl.getAttribLocation(program,name);
    gl.enableVertexAttribArray(attribute);
    gl.vertexAttribPointer(attribute,size,gl.FLOAT,false,28,offset);
  }
  const u = Object.fromEntries(["scale","rotation","framing","direction","intensity","gloss","grain","material","pigment"].map(name => [name,gl.getUniformLocation(program,name)]));
  gl.enable(gl.DEPTH_TEST);
  function draw(width,height) {
    if (canvas.width !== width || canvas.height !== height) {
      canvas.width = width;
      canvas.height = height;
    }
    gl.viewport(0,0,width,height);
    gl.clearColor(0,0,0,0);
    gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
    const aspect = width/height;
    const framing = (3.85/5.8)*state.zoom;
    gl.uniform2f(u.framing,framing/Math.max(1,aspect),framing*Math.min(1,aspect));
    gl.uniform2f(u.rotation,state.yaw,state.pitch);
    gl.uniform3f(u.scale,state.width/100,state.height/100,.016+state.depth*.0032);
    const az = radians(state.azimuth), elev = radians(state.elevation);
    gl.uniform3f(u.direction,Math.cos(elev)*Math.sin(az),Math.sin(elev),Math.cos(elev)*Math.cos(az));
    gl.uniform1f(u.intensity,state.intensity/100);
    gl.uniform1f(u.gloss,state.gloss/100);
    gl.uniform1f(u.grain,state.grain/100);
    gl.uniform1f(u.material,state.material);
    gl.uniform3f(u.pigment,...colorChannels(state.color));
    gl.drawArrays(gl.TRIANGLES,0,mesh.length/7);
  }
  return draw;
}

function makeSoftwareRenderer() {
  const context = canvas.getContext("2d",{alpha:true});
  if (!context) throw new Error("Canvas unavailable");
  const mesh = createMesh(outlinePoints(byId("outline").getAttribute("d")));
  const vertices = [];
  // Subdivide the broad faces so reflections interpolate smoothly across them.
  function subdivide(a,b,c) {
    const size = (p,q) => Math.hypot(p[0]-q[0],p[1]-q[1]);
    const ab=size(a,b),bc=size(b,c),ca=size(c,a);
    const longest=Math.max(ab,bc,ca);
    if (longest < .13 || a[5] !== b[5] || a[5] !== c[5] || Math.abs(a[5]) !== 1) {
      vertices.push(a,b,c);
      return;
    }
    const middle = (p,q) => p.map((value,i) => (value+q[i])/2);
    if (longest === ab) {
      const m=middle(a,b);
      subdivide(a,m,c); subdivide(m,b,c);
    } else if (longest === bc) {
      const m=middle(b,c);
      subdivide(a,b,m); subdivide(a,m,c);
    } else {
      const m=middle(c,a);
      subdivide(a,b,m); subdivide(m,b,c);
    }
  }
  for (let i=0;i<mesh.length;i+=21) {
    subdivide(mesh.slice(i,i+7),mesh.slice(i+7,i+14),mesh.slice(i+14,i+21));
  }
  let target, zBuffer;
  const dot = (a,b) => a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
  const normalize = vector => {
    const length=Math.hypot(...vector);
    return vector.map(value => value/(length || 1));
  };
  const box = (p,width,edge) => {
    const t=clamp((Math.abs(p)-width)/edge,0,1);
    return 1-t*t*(3-2*t);
  };
  return function draw(width,height) {
    if (canvas.width !== width || canvas.height !== height) {
      canvas.width=width;
      canvas.height=height;
    }
    if (!target || target.width !== width || target.height !== height) {
      target=context.createImageData(width,height);
      zBuffer=new Float32Array(width*height);
    }
    zBuffer.fill(Infinity);
    const pixels=target.data, packed=new Uint32Array(pixels.buffer);
    packed.fill(0);
    const cy=Math.cos(state.yaw), sy=Math.sin(state.yaw);
    const cx=Math.cos(state.pitch), sx=Math.sin(state.pitch);
    function rotate(x,y,z) {
      const zz=-sy*x+cy*z;
      return [cy*x+sy*z,cx*y-sx*zz,sx*y+cx*zz];
    }
    const az=radians(state.azimuth), elev=radians(state.elevation);
    const light=[Math.cos(elev)*Math.sin(az),Math.sin(elev),Math.cos(elev)*Math.cos(az)];
    const intensity=state.intensity/100, gloss=state.gloss/100, grain=state.grain/100;
    const scaleX=state.width/100, scaleY=state.height/100;
    const depth=.016+state.depth*.0032;
    const framing=(3.85/5.8)*state.zoom*Math.min(width,height)/2;
    const pigment=colorChannels(state.color);
    const projected=vertices.map(([x,y,side,nx,ny,nz,offset]) => {
      const world=rotate(x*scaleX,y*scaleY,side*depth+offset);
      const n=normalize(rotate(nx/scaleX,ny/scaleY,nz));
      const distance=5.8-world[2];
      const eye=normalize([-world[0],-world[1],distance]);
      const studioNormal=normalize([n[0]+x*.20*Math.abs(n[2]),n[1]+y*.12*Math.abs(n[2]),n[2]]);
      const angle=dot(eye,studioNormal);
      const reflected=studioNormal.map((value,i) => 2*angle*value-eye[i]);
      const half=normalize(light.map((value,i) => value+eye[i]));
      const facing=Math.max(dot(n,light),0);
      const highlight=Math.max(dot(studioNormal,half),0)**(6+52*gloss);
      const rim=(1-Math.max(dot(n,eye),0))**3.1;
      const strip=box(reflected[0]+reflected[1]*.24-.57,.047,.105)*box(reflected[1]-.16,.45,.18);
      const fill=box(reflected[1]+.63,.07,.19)*.34;
      const key=Math.max(dot(reflected,light),0)**(8+23*gloss);
      const bevelT=clamp((1-Math.abs(nz)-.04)/.24,0,1);
      const edge=Math.max(dot(n,[.62,.32,.717]),0)**16*bevelT*bevelT*(3-2*bevelT);
      const reflection=(strip*.28+fill)*gloss+intensity*(highlight*.24+key*.28+edge*gloss*.95);
      let value=.012+.026*facing*intensity+reflection+rim*(.025+gloss*.17);
      if (state.material === 1) value=.038+facing*intensity*.32+reflection*(.22+.30*gloss)+rim*.06;
      if (state.material === 2) value=.09+facing*intensity*.12+reflection*1.17+strip*.55+fill*.48+rim*.27;
      const illumination=clamp(.42+.53*facing*intensity+.23*value-.15*rim,.17,1.04);
      let specular=clamp(value*(.42+.34*gloss),0,.83);
      if (state.material === 2) specular=clamp(specular*1.45+.09,0,.9);
      const rgb=pigment.map(channel => channel*illumination*(1-specular)+specular);
      return [width/2+world[0]*framing,height/2-world[1]*framing,distance,...rgb];
    });
    for (let i=0;i<projected.length;i+=3) {
      const a=projected[i], b=projected[i+1], c=projected[i+2];
      const area=cross(a,b,c);
      if (Math.abs(area)<.0001) continue;
      const left=Math.max(0,Math.floor(Math.min(a[0],b[0],c[0])));
      const right=Math.min(width-1,Math.ceil(Math.max(a[0],b[0],c[0])));
      const top=Math.max(0,Math.floor(Math.min(a[1],b[1],c[1])));
      const bottom=Math.min(height-1,Math.ceil(Math.max(a[1],b[1],c[1])));
      const stepU=(b[1]-c[1])/area, stepV=(c[1]-a[1])/area;
      for (let y=top;y<=bottom;y++) {
        let index=y*width+left;
        const point=[left+.5,y+.5];
        let u=cross(b,c,point)/area, v=cross(c,a,point)/area;
        for (let x=left;x<=right;x++,index++,u+=stepU,v+=stepV) {
          const w=1-u-v;
          if (u<-.000001 || v<-.000001 || w<-.000001) continue;
          const distance=u*a[2]+v*b[2]+w*c[2];
          if (distance>=zBuffer[index]) continue;
          zBuffer[index]=distance;
          const seed=Math.imul(x+317,374761393)+Math.imul(y+101,668265263);
          const noise=((Math.imul(seed^(seed>>>13),1274126177)>>>16)&255)/255-.5;
          const texture=noise*grain*.23;
          const red=Math.round(clamp(u*a[3]+v*b[3]+w*c[3]+texture,0,1)*255);
          const green=Math.round(clamp(u*a[4]+v*b[4]+w*c[4]+texture,0,1)*255);
          const blue=Math.round(clamp(u*a[5]+v*b[5]+w*c[5]+texture,0,1)*255);
          packed[index]=(255<<24)|(blue<<16)|(green<<8)|red;
        }
      }
    }
    context.putImageData(target,0,0);
  };
}

let render, request = 0, lastTime = 0, exporting = false;
function renderViewport() {
  const ratio = Math.min(window.devicePixelRatio || 1,2,1280/Math.max(1,canvas.clientWidth,canvas.clientHeight));
  render(Math.max(1,Math.round(canvas.clientWidth*ratio)),Math.max(1,Math.round(canvas.clientHeight*ratio)));
}

function frame(time) {
  request = 0;
  if (state.spin && lastTime) state.yaw += Math.min(time-lastTime,50)*.00055;
  lastTime = state.spin ? time : 0;
  if (!exporting) renderViewport();
  if (state.spin) invalidate();
}

function invalidate() {
  if (!request) request = requestAnimationFrame(frame);
}

function readControls() {
  for (const input of controls) {
    const val = input.valueAsNumber;
    state[input.id] = val;
    const unit = ["azimuth","elevation"].includes(input.id) ? "°" : "%";
    input.previousElementSibling.value = val + unit;
    input.style.setProperty("--progress",`${(val-Number(input.min))*100/(Number(input.max)-Number(input.min))}%`);
  }
}

function updateButtons() {
  for (const button of materials) button.setAttribute("aria-pressed",Number(button.dataset.material) === state.material);
  for (const button of backgrounds) button.setAttribute("aria-pressed",button.dataset.background === state.background);
  for (const button of palette) button.setAttribute("aria-pressed",button.dataset.color === state.color);
  stage.dataset.scene=state.background;
  colorControl.value=state.color;
  byId("spin").setAttribute("aria-pressed",state.spin);
  byId("zoom-reset").textContent = `${Math.round(state.zoom*100)}%`;
}

function update() {
  updateButtons();
  invalidate();
}

function zoomBy(factor) {
  state.zoom = clamp(state.zoom*factor,.45,2.25);
  update();
}

function bind() {
  for (const input of controls) input.addEventListener("input",() => {readControls(); invalidate();});
  for (const button of materials) button.addEventListener("click",() => {state.material=Number(button.dataset.material); update();});
  for (const button of backgrounds) button.addEventListener("click",() => {state.background=button.dataset.background; update();});
  for (const button of palette) button.addEventListener("click",() => {state.color=button.dataset.color; update();});
  colorControl.addEventListener("input",() => {state.color=colorControl.value; update();});
  byId("spin").addEventListener("click",() => {state.spin=!state.spin; lastTime=0; update();});
  byId("front").addEventListener("click",() => {Object.assign(state,{yaw:0,pitch:0,spin:false}); update();});
  byId("zoom-in").addEventListener("click",() => zoomBy(1.15));
  byId("zoom-out").addEventListener("click",() => zoomBy(1/1.15));
  byId("zoom-reset").addEventListener("click",() => {state.zoom=1; update();});
  byId("reset").addEventListener("click",() => {
    Object.assign(state,start);
    for (const input of controls) input.value=input.defaultValue;
    readControls();
    update();
  });
  byId("export").addEventListener("click",saveImage);
  canvas.addEventListener("wheel",event => {
    event.preventDefault();
    zoomBy(Math.exp(-clamp(event.deltaY,-120,120)*.002));
  },{passive:false});
  canvas.addEventListener("keydown",event => {
    const movement = {ArrowLeft:[-.12,0],ArrowRight:[.12,0],ArrowUp:[0,-.12],ArrowDown:[0,.12]}[event.key];
    if (movement) {
      event.preventDefault();
      rotateBy(...movement);
    } else if (["+","=","-","_"].includes(event.key)) {
      event.preventDefault();
      zoomBy(["+","="].includes(event.key) ? 1.15 : 1/1.15);
    }
  });
  const pointers = new Map();
  const distanceBetween = () => {
    const [a,b] = pointers.values();
    return Math.hypot(a.x-b.x,a.y-b.y);
  };
  canvas.addEventListener("pointerdown",event => {
    if (event.button !== 0 || pointers.size >= 2) return;
    canvas.setPointerCapture(event.pointerId);
    pointers.set(event.pointerId,{x:event.clientX,y:event.clientY});
    canvas.classList.add("dragging");
    state.spin=false;
    update();
  });
  canvas.addEventListener("pointermove",event => {
    const previous = pointers.get(event.pointerId);
    if (!previous) return;
    const before = pointers.size === 2 ? distanceBetween() : 0;
    pointers.set(event.pointerId,{x:event.clientX,y:event.clientY});
    if (pointers.size === 2) {
      const after = distanceBetween();
      if (before > 1 && after > 1) zoomBy(after/before);
    } else {
      rotateBy((event.clientX-previous.x)*.009,(event.clientY-previous.y)*.009);
    }
  });
  function release(event) {
    pointers.delete(event.pointerId);
    if (!pointers.size) canvas.classList.remove("dragging");
  }
  for (const event of ["pointerup","pointercancel","lostpointercapture"]) canvas.addEventListener(event,release);
  new ResizeObserver(invalidate).observe(canvas);
}

function rotateBy(yaw,pitch) {
  state.yaw=(state.yaw+yaw)%(2*Math.PI);
  state.pitch=(state.pitch+pitch)%(2*Math.PI);
  state.spin=false;
  update();
}

function saveImage() {
  if (exporting) return;
  exporting=true;
  const button=byId("export");
  button.disabled=true;
  byId("status").textContent="";
  const image=document.createElement("canvas");
  image.width=1080;
  image.height=1350;
  const context=image.getContext("2d");
  context.fillStyle=backgroundsForExport[state.background];
  context.fillRect(0,0,image.width,image.height);
  if (state.background === "landscape" && backdrop.complete && backdrop.naturalWidth) {
    const scale=Math.max(image.width/backdrop.naturalWidth,image.height/backdrop.naturalHeight);
    const width=backdrop.naturalWidth*scale, height=backdrop.naturalHeight*scale;
    context.drawImage(backdrop,(image.width-width)/2,(image.height-height)/2,width,height);
  }
  render(image.width,image.height);
  context.drawImage(canvas,0,0);
  image.toBlob(blob => {
    exporting=false;
    button.disabled=false;
    invalidate();
    if (!blob) {
      announceError("לא ניתן לשמור את התמונה. אפשר לנסות שוב.");
      return;
    }
    const url=URL.createObjectURL(blob);
    const link=document.createElement("a");
    link.href=url;
    link.download="lamed-3d.png";
    link.click();
    setTimeout(() => URL.revokeObjectURL(url),10000);
    byId("status").textContent="התמונה מוכנה להורדה";
  },"image/png");
}

function announceError(message) {
  byId("error").textContent=message;
  byId("error").hidden=false;
}

try {
  render=makeRenderer();
  readControls();
  bind();
  update();
  canvas.addEventListener("webglcontextlost",event => {
    event.preventDefault();
    cancelAnimationFrame(request);
    request=0;
    state.spin=false;
    byId("export").disabled=true;
    announceError("תצוגת התלת־ממד נעצרה. מנסה לשחזר אותה.");
  });
  canvas.addEventListener("webglcontextrestored",() => {
    try {
      render=makeRenderer();
      byId("error").hidden=true;
      byId("export").disabled=false;
      update();
    } catch(error) {
      console.error(error);
      announceError("לא ניתן לשחזר את התצוגה. אפשר לרענן את הדף.");
    }
  });
} catch(error) {
  console.error(error);
  for (const control of document.querySelectorAll("button,input")) control.disabled=true;
  announceError("לא ניתן להפעיל את תצוגת התלת־ממד. אפשר לרענן את הדף.");
}
